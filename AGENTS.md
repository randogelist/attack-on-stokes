# Git workflow

When integrating work into local `main`, include local branch cleanup in the same task.

- After updating and verifying local `main`, identify the local topic and integration branches whose work landed in it, including branches created for the task. Before finishing, delete each merged branch with `git branch -d`.
- Verify each branch tip against local `main` with `git merge-base --is-ancestor <branch> main`. For a squash, rebase or cherry-pick, verify that the complete change landed and that the branch has no later work. Investigate any refused deletion and keep the branch if its status is uncertain.
- Check `git worktree list` before cleanup. Release branches from clean, idle worktrees owned by the task first. Preserve active worktrees, user files and pending edits. Keep `main` and any branch the user asked to retain.
- Report which local branches were deleted and give the reason for any merged topic branch still open.
- Keep topic and integration branches local. When publication is requested, push only to the existing remote `main`. Local cleanup never implies permission to change remote branch names or delete remote branches.

## Mathlib nativization

For work on the active package’s Mathlib imports, report closed and open import sites in progress updates. Record verified caller-level replacements with `!=!` in `endpoints/native-imports/replacements.tsv`, then run `python3 ci/list_native_imports.py` with the pinned compiler to refresh the root index and meter before publication.
