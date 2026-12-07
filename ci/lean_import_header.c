/* Fast path for ordinary Lean import headers. The caller handles other syntax. */
#include <stddef.h>
#include <string.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT __attribute__((visibility("default")))
#endif

enum Kind { END, IDENTIFIER, DOT, COMMAND, DOC_COMMENT, FALLBACK };

struct Token {
    const unsigned char *start;
    size_t size;
    enum Kind kind;
};

struct Input {
    const unsigned char *next;
    const unsigned char *end;
};

static int space(unsigned char c)
{
    return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v' || c == '\f';
}

static int ident_start(unsigned char c)
{
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
}

static int ident_continue(unsigned char c)
{
    return ident_start(c) || (c >= '0' && c <= '9') || c == '\'' || c == '!' || c == '?';
}

static int pair(const unsigned char *p, const unsigned char *end,
                unsigned char first, unsigned char second)
{
    return end - p >= 2 && p[0] == first && p[1] == second;
}

static struct Token next_token(struct Input *input)
{
    const unsigned char *p = input->next;
    const unsigned char *end = input->end;
    while (p < end) {
        if (space(*p)) {
            ++p;
        } else if (pair(p, end, '-', '-')) {
            while (p < end && *p != '\n')
                ++p;
        } else if (pair(p, end, '/', '-')) {
            const unsigned char *start = p;
            p += 2;
            int documentation = p < end && (*p == '!' || *p == '-');
            if (documentation)
                ++p;
            size_t depth = 1;
            while (p < end && depth != 0) {
                if (pair(p, end, '/', '-')) {
                    ++depth;
                    p += 2;
                } else if (pair(p, end, '-', '/')) {
                    --depth;
                    p += 2;
                } else {
                    ++p;
                }
            }
            if (depth != 0)
                return (struct Token){p, 0, documentation ? COMMAND : FALLBACK};
            if (documentation) {
                input->next = p;
                return (struct Token){start, (size_t)(p - start), DOC_COMMENT};
            }
        } else {
            break;
        }
    }

    struct Token token = {p, 0, END};
    if (p < end) {
        if (ident_start(*p)) {
            ++p;
            while (p < end && ident_continue(*p))
                ++p;
            token.kind = p < end && *p >= 128 ? FALLBACK : IDENTIFIER;
        } else {
            token.kind = *p == '.' ? DOT : *p >= 128 ? FALLBACK : COMMAND;
            ++p;
        }
        token.size = (size_t)(p - token.start);
    }
    input->next = p;
    return token;
}

static int keyword(struct Token token, const char *word, size_t size)
{
    return token.kind == IDENTIFIER && token.size == size
        && memcmp(token.start, word, size) == 0;
}

#define IS(token, word) keyword(token, word, sizeof(word) - 1)

static int append(char **out, size_t *remaining, const void *bytes, size_t size)
{
    if (size > *remaining)
        return 0;
    memcpy(*out, bytes, size);
    *out += size;
    *remaining -= size;
    return 1;
}

/* Return newline-separated names, -1 for fallback, or -2 for a late import. */
EXPORT ptrdiff_t lean_scan_imports(const unsigned char *source, size_t length,
                                 char *buffer, size_t capacity)
{
    struct Input input = {source, source + length};
    if (length >= 3 && memcmp(source, "\xef\xbb\xbf", 3) == 0)
        input.next += 3;

    char *out = buffer;
    struct Token token = next_token(&input);
    if (IS(token, "module"))
        token = next_token(&input);
    if (IS(token, "prelude")) {
        token = next_token(&input);
    } else if (!append(&out, &capacity, "Init\n", 5)) {
        return -1;
    }

    for (;;) {
        if (IS(token, "public"))
            token = next_token(&input);
        if (IS(token, "meta"))
            token = next_token(&input);
        if (token.kind == DOC_COMMENT) {
            do {
                token = next_token(&input);
            } while (token.kind == DOC_COMMENT);
            if (IS(token, "public"))
                token = next_token(&input);
            if (IS(token, "meta"))
                token = next_token(&input);
            if (IS(token, "import"))
                return -2;
            return token.kind == FALLBACK ? -1 : out - buffer;
        }
        if (!IS(token, "import"))
            return token.kind == FALLBACK ? -1 : out - buffer;

        token = next_token(&input);
        if (IS(token, "all"))
            token = next_token(&input);
        for (;;) {
            if (token.kind != IDENTIFIER
                || !append(&out, &capacity, token.start, token.size))
                return -1;
            token = next_token(&input);
            if (token.kind != DOT)
                break;
            if (!append(&out, &capacity, ".", 1))
                return -1;
            token = next_token(&input);
        }
        if (!append(&out, &capacity, "\n", 1))
            return -1;
    }
}
