#!/usr/bin/env node
// Lean 4.35.0-rc3 to 4.33.0 source-only compatibility porter.
import fs from "node:fs";
import path from "node:path";

const PIN = {
  "source": {
    "lean": "4.35.0-rc3",
    "leanCommit": "470d5ce1400764999581fd26d5d72b00d990b0f4",
    "mathlib": "3cb72cfd416d1b5ec4b930d67648ef036a5df24f"
  },
  "target": {
    "lean": "4.33.0",
    "leanCommit": "d8b18978322de05a8f3dba51ef03cf5461676c17",
    "mathlib": "db584cd6d46c92f209a44c0f1c829460d327499d"
  }
};
const RULES = [
  {
    "id": "ITE_LEFT",
    "from": "ite_eq_left",
    "to": "if_pos",
    "confidence": "native",
    "source": "src/Init/Core.lean",
    "evidence": "48015335865/147303007392"
  },
  {
    "id": "ITE_RIGHT",
    "from": "ite_eq_right",
    "to": "if_neg",
    "confidence": "native",
    "source": "src/Init/Core.lean",
    "evidence": "48015335865/147303007392"
  },
  {
    "id": "DITE_LEFT",
    "from": "dite_eq_left",
    "to": "dif_pos",
    "confidence": "source",
    "source": "src/Init/Core.lean",
    "evidence": null
  },
  {
    "id": "DITE_RIGHT",
    "from": "dite_eq_right",
    "to": "dif_neg",
    "confidence": "source",
    "source": "src/Init/Core.lean",
    "evidence": null
  },
  {
    "id": "NAT_DIV_ITE",
    "from": "Nat.div_eq_ite",
    "to": "Nat.div_eq",
    "confidence": "source",
    "source": "src/Init/Data/Nat/Div/Basic.lean",
    "evidence": null
  },
  {
    "id": "NAT_MOD_ITE",
    "from": "Nat.mod_eq_ite",
    "to": "Nat.mod_eq",
    "confidence": "source",
    "source": "src/Init/Data/Nat/Div/Basic.lean",
    "evidence": null
  },
  {
    "id": "BOOL_FALSE",
    "from": "Bool.eq_false_of_ne_true",
    "to": "eq_false_of_ne_true",
    "confidence": "source",
    "source": "src/Init/Prelude.lean",
    "evidence": null
  },
  {
    "id": "BOOL_TRUE",
    "from": "Bool.eq_true_of_ne_false",
    "to": "eq_true_of_ne_false",
    "confidence": "source",
    "source": "src/Init/Prelude.lean",
    "evidence": null
  }
];
const WATCH = {
  "Decidable.rec": "Decidable representation/eliminator drift; rederive in 4.33.",
  "Decidable.casesOn": "Decidable representation/eliminator drift; rederive in 4.33.",
  "Decidable.falseTrueCases": "New Decidable eliminator; do not mechanically substitute.",
  "rwa": "Tactic behavior differs; inspect rewritten hypothesis and goal.",
  "constructor!": "Tactic availability and constructor selection need review.",
  "vcgen": "Newer verification-condition generator; no automatic tactic downgrade.",
  "vcgen?": "Newer verification-condition generator; no automatic tactic downgrade.",
  "Circle.nnnorm_coe": "Newer Circle nonnegative norm lemma; explicit old norm proof needed.",
  "Circle.enorm_coe": "Newer Circle extended norm lemma; explicit old norm proof needed.",
  "ite_true": "Name exists in both releases, but implicit Decidable parameters differ.",
  "ite_false": "Name exists in both releases, but implicit Decidable parameters differ.",
  "dite_true": "Name exists in both releases, but implicit Decidable parameters differ.",
  "dite_false": "Name exists in both releases, but implicit Decidable parameters differ.",
  "Nat.powMod": "Newer computation API; availability and reduction proof need review.",
  "Lean.trustCompiler": "Not an approved proof dependency; do not introduce.",
  "native_decide": "Do not substitute for kernel-checked numerical certificates.",
  "backward.isDefEq.respectTransparency.instanceSearchTypes": "Option and instance inference differ; review instead of disabling safeguards.",
  "backward.isDefEq.throwOnStuckAfterApp": "Option and elaboration differ; review instead of disabling safeguards."
};
const SCHEMA = "lean-backporter-plan-v1";

function maskLean(source) {
  let i=0, start=0, chunks=[], issues=[], quotedNames=[];
  const hide=(a,b)=>{chunks.push(source.slice(start,a)); chunks.push(source.slice(a,b).replace(/[^\r\n]/g," ")); start=b; i=b;};
  while(i<source.length) {
    if(source.startsWith("--",i)) {
      let j=source.indexOf("\n",i+2); hide(i,j<0?source.length:j); continue;
    }
    if(source.startsWith("/-",i)) {
      let j=i+2,d=1;
      while(j<source.length&&d) {
        if(source.startsWith("/-",j)){d++;j+=2;}
        else if(source.startsWith("-/",j)){d--;j+=2;}
        else j++;
      }
      if(d) issues.push("Unterminated block comment");
      hide(i,j);continue;
    }
    if(source[i]==="r"&&(i===0||!/[\p{L}\p{N}\p{M}_']/u.test(source[i-1]))) {
      let k=i+1;while(source[k]==="#")k++;
      if(source[k]==='"'){
        const close='"'+source.slice(i+1,k);
        const j=source.indexOf(close,k+1);
        if(j<0)issues.push("Unterminated raw string");
        hide(i,j<0?source.length:j+close.length);continue;
      }
    }
    if(source[i]==='"'){
      let j=i+1,done=false;
      while(j<source.length){if(source[j]==="\\"){j=Math.min(j+2,source.length);continue;}if(source[j]==='"'){j++;done=true;break;}j++;}
      if(!done)issues.push("Unterminated string");
      hide(i,j);continue;
    }
    if(source[i]==="«"){
      const j=source.indexOf("»",i+1);
      if(j<0)issues.push("Unterminated quoted identifier");
      else quotedNames.push(source.slice(i+1,j));
      hide(i,j<0?source.length:j+1);continue;
    }
    if(source[i]==="'"&&(i===0||!/[\p{L}\p{N}\p{M}_']/u.test(source[i-1]))){
      const m=source.slice(i,i+16).match(/^'(?:\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.)|[^'\\\r\n])'/u);
      if(m){hide(i,i+m[0].length);continue;}
    }
    i++;
  }
  chunks.push(source.slice(start));
  return {mask:chunks.join(""),issues,quotedNames};
}

function tokens(s) {
  return [...s.matchAll(/[\p{L}\p{N}\p{M}_'!?]+(?:\.[\p{L}\p{N}\p{M}_'!?]+)*/gu)].map(m=>({name:m[0],start:m.index,end:m.index+m[0].length}));
}

function lineColumn(s,n) {
  const last=s.lastIndexOf("\n",n-1);
  return {line:s.slice(0,n).split("\n").length,column:n-last};
}

function proofRegions(mask) {
  const lines=mask.split("\n");
  let off=0; const loc=lines.map(s=>{const x={s,off,indent:(s.match(/^[ \t]*/)||[""])[0].length};off+=s.length+1;return x;});
  let regions=[];
  const decl=/^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|local|scoped|public)[ \t]+)*(?:theorem|lemma|example)\b/;
  for(let i=0;i<loc.length;i++){
    const a=loc[i];if(!decl.test(a.s))continue;
    let j=i+1;while(j<loc.length&&(!loc[j].s.trim()||loc[j].indent>a.indent))j++;
    const end=j<loc.length?loc[j].off:mask.length;
    const block=mask.slice(a.off,end);
    let stack=[], pos=-1;
    for(let k=0;k<block.length;k++){
      const c=block[k];
      if("([{⟨".includes(c))stack.push(c);
      else if(")]}⟩".includes(c)){if(!stack.length)break;stack.pop();}
      if(!stack.length&&block.startsWith(":=",k)){
        const m=block.slice(k).match(/^:=\s*by\b/);
        if(m)pos=a.off+k+m[0].length;
        break;
      }
    }
    if(pos>=0)regions.push({start:pos,end});
  }
  return regions;
}

function listRanges(mask,regions) {
  let out=[];
  const pattern=/(?:^|[\s;·])(?:simp_rw|nth_rw|rewrite|simpa|simp|erw|rw)(?:[ \t]+only)?(?:[ \t]+\d+(?:[ \t]+\d+)*)?[ \t]*\[/gm;
  for(const reg of regions){
    const block=mask.slice(reg.start,reg.end);
    for(const m of block.matchAll(pattern)){
      const start=reg.start+m.index+m[0].length;
      let j=start,d=1;
      while(j<reg.end&&d){if(mask[j]==="[")d++;if(mask[j]==="]")d--;j++;}
      if(!d)out.push({start,end:j-1});
    }
  }
  return out;
}

function itemHead(mask,r,pos) {
  if(pos<r.start||pos>=r.end)return false;
  let stack=[],last=r.start;
  for(let i=r.start;i<pos;i++){
    const c=mask[i];
    if("([{⟨".includes(c))stack.push(c);
    else if(")]}⟩".includes(c)){if(!stack.length)return false;stack.pop();}
    else if(c===","&&!stack.length)last=i+1;
  }
  return !stack.length&&/^\s*(?:[←@-]\s*)*$/.test(mask.slice(last,pos));
}

function circleRecipe(rel,source,mask) {
  if(rel.replace(/\\/g,"/")!=="OddZeta/PNT/Fourier.lean")return [];
  const re=/^theorem nnnorm_eq_of_mem_circle \(z : Circle\) : ‖z\.val‖₊ = 1 :=\r?\n  NNReal\.coe_eq_one\.mp \(by (?:simp|simpa only \[NNReal\.coe_one\] using Circle\.norm_coe z)\)/gm;
  const hits=[...source.matchAll(re)];
  if(hits.length!==1)return [];
  const m=hits[0];if(mask.slice(m.index,m.index+m[0].length)!==m[0])return [];
  const nl=m[0].includes("\r\n")?"\r\n":"\n";
  const i=m.index+m[0].indexOf(nl)+nl.length;
  return [{rule:"CIRCLE_NNNORM_433",start:i,end:m.index+m[0].length,old:source.slice(i,m.index+m[0].length),replacement:["  NNReal.coe_eq_one.mp (by","    change ‖(z : ℂ)‖ = 1","    exact Circle.norm_coe z)"].join(nl),confidence:"native",...lineColumn(source,i)}];
}

function transform(rel,source,includeSource=false) {
  const {mask,issues,quotedNames}=maskLean(source);
  const ts=tokens(mask), regions=proofRegions(mask), ranges=listRanges(mask,regions);
  let edits=[],review=[],watch=[];
  const metaprogram=mask.includes("`")||/^[ \t]*(?:macro|macro_rules|elab|elab_rules|syntax)\b/m.test(mask);
  if(metaprogram)issues.push("Quotation or metaprogramming syntax: automatic edits suppressed");
  for(const rule of RULES){
    const hits=ts.filter(t=>t.name===rule.from);
    if(!hits.length)continue;
    const eligible=t=>ranges.some(r=>itemHead(mask,r,t.start));
    const hasOther=hits.some(t=>!eligible(t));
    const escaped=rule.to.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
    const possibleShadow=quotedNames.some(n=>[rule.from,rule.to,rule.from.split(".").at(-1),rule.to.split(".").at(-1)].includes(n))
      ||new RegExp("(?:^|\\s)(?:theorem|lemma|def|abbrev|axiom|opaque|variable|have|let|intro|fun)\\s+"+escaped+"(?=\\W|$)","m").test(mask)
      ||new RegExp("[({\\[]\\s*"+escaped+"\\s*:","m").test(mask);
    for(const t of hits){
      let reason=null;
      if(issues.length)reason="Lexical/quotation guard";
      else if(rule.confidence==="source"&&!includeSource)reason="Source-matched only; opt in or review";
      else if(hasOther)reason="Occurrence outside a recognized proof rewrite-list head; possible binding";
      else if(possibleShadow)reason="Possible shadowing of source or replacement name";
      else if(!eligible(t))reason="Unrecognized tactic context";
      const item={rule:rule.id,start:t.start,end:t.end,old:rule.from,replacement:rule.to,confidence:rule.confidence,...lineColumn(source,t.start)};
      if(reason)review.push({...item,reason});else edits.push(item);
    }
  }
  for(const t of ts)if(Object.prototype.hasOwnProperty.call(WATCH,t.name))watch.push({name:t.name,...lineColumn(source,t.start),reason:WATCH[t.name]});
  for(const m of mask.matchAll(/\bdecide[ \t]+\+kernel\b/g))watch.push({name:"decide +kernel",...lineColumn(source,m.index),reason:"Retain kernel certificate; check availability/performance on 4.33, never substitute native_decide."});
  if(!issues.length)edits.push(...circleRecipe(rel,source,mask));
  edits.sort((a,b)=>a.start-b.start);
  let out="",end=0;
  for(const e of edits){if(e.start<end||source.slice(e.start,e.end)!==e.old)throw Error("Overlapping/stale edit "+rel);out+=source.slice(end,e.start)+e.replacement;end=e.end;}
  out+=source.slice(end);
  return {edits,review,watch,issues,after:out};
}

function sourceCatalog(rel,source) {
  const {mask}=maskLean(source);
  const declRe=/^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|local|scoped|public|partial|unsafe)[ \t]+)*(?:theorem|lemma|def|abbrev|opaque|alias|inductive|structure|class)[ \t]+([\p{L}\p{N}\p{M}_'!?]+(?:\.[\p{L}\p{N}\p{M}_'!?]+)*)/gmu;
  const declarations=[...mask.matchAll(declRe)].map(m=>{
    const name=m[1],idx=m.index+m[0].lastIndexOf(name);
    let end=mask.indexOf("\n",idx);if(end<0)end=mask.length;
    const head=source.slice(m.index,end).trim().replace(/\s+/g," ");
    return {name,path:rel,line:lineColumn(mask,idx).line,header:head.split(/\s+:=\s+/)[0]};
  });
  const depr=/@\[\s*deprecated\s+([\p{L}\p{N}\p{M}_'!?]+(?:\.[\p{L}\p{N}\p{M}_'!?]+)*)[^\]]*\]\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|public)\s+)*(?:theorem|lemma|def|abbrev|alias)\s+([\p{L}\p{N}\p{M}_'!?]+(?:\.[\p{L}\p{N}\p{M}_'!?]+)*)/gu;
  return {declarations,aliases:[...mask.matchAll(depr)].map(m=>({from:m[1],to:m[2],path:rel,line:lineColumn(mask,m.index).line})),imports:[...mask.matchAll(/^\s*(?:(?:public|private|meta)\s+)*import\s+([^\r\n]+)/gm)].map(m=>m[1].trim())};
}

function compareCatalogs(oldCatalog,newCatalog) {
  const oldNames=new Map(),newNames=new Map();
  const add=(m,d)=>{for(const k of new Set([d.name,d.name.split(".").at(-1)])){if(!m.has(k))m.set(k,[]);m.get(k).push(d);}};
  for(const c of Object.values(oldCatalog))for(const d of c.declarations)add(oldNames,d);
  for(const c of Object.values(newCatalog))for(const d of c.declarations)add(newNames,d);
  const candidates=[],oldPaths=Object.keys(oldCatalog),newPaths=Object.keys(newCatalog);
  for(const c of Object.values(newCatalog))for(const a of c.aliases){
    const old=(oldNames.get(a.to)||[]).filter(d=>d.path===a.path);
    if(!old.length)continue;
    const newer=newNames.get(a.from)||newNames.get(a.from.split(".").at(-1))||[];
    if(!newer.length)continue;
    const existingOld=oldNames.get(a.from)||oldNames.get(a.from.split(".").at(-1))||[];
    candidates.push({...a,oldDeclaration:old,newDeclaration:newer.slice(0,8),newNameAlreadyInOld:existingOld.length>0,classification:"REVIEW_ONLY_NOT_NAME_RESOLUTION_OR_TYPE_EQUIVALENCE"});
  }
  const changedImports=[],headerChanges=[];
  for(const rel of oldPaths){if(!Object.prototype.hasOwnProperty.call(newCatalog,rel))continue;const a=oldCatalog[rel],b=newCatalog[rel];
    if(JSON.stringify(a.imports)!==JSON.stringify(b.imports))changedImports.push({path:rel,old:a.imports,new:b.imports});
    const byName=new Map(b.declarations.map(d=>[d.name,d]));
    for(const d of a.declarations){const n=byName.get(d.name);if(n&&n.header!==d.header)headerChanges.push({path:rel,name:d.name,old:d.header,new:n.header,classification:"FIRST_LINE_DRIFT_REVIEW_ONLY"});}
  }
  return {oldFileCount:oldPaths.length,newFileCount:newPaths.length,addedFiles:newPaths.filter(x=>!Object.prototype.hasOwnProperty.call(oldCatalog,x)),removedFiles:oldPaths.filter(x=>!Object.prototype.hasOwnProperty.call(newCatalog,x)),candidates,changedImports,headerChanges};
}

function diagnoseLog(log,binding) {
  const keys=["request_id","source_repo","source_commit","package_dir","target","slot","github_run_id","github_run_attempt"];
  if(!binding||keys.some(k=>typeof binding[k]!=="string"||!binding[k]))throw Error("Exact eight-field request binding required");
  const lines=log.split(/\r?\n/),events=[];
  for(let i=0;i<lines.length;i++){
    const m=lines[i].match(/LEANER_TEST\s+(\{.*\})\s*$/);
    if(!m)continue;
    try{const x=JSON.parse(m[1]);if(keys.every(k=>String(x[k])===binding[k]))events.push({index:i,...x});}catch{}
  }
  const ends=events.filter(e=>e.event==="finished");
  if(ends.length!==1||!Number.isInteger(ends[0].exit_code))return {classification:"UNKNOWN_NO_UNIQUE_MATCHING_TERMINAL_RECEIPT",binding,matchingEvents:events.map(x=>({event:x.event,phase:x.phase}))};
  const e=ends[0],starts=events.filter(x=>x.event==="running"&&x.phase===e.phase&&x.index<e.index);
  if(starts.length<1&&e.phase==="build")return {classification:"UNKNOWN_NO_MATCHING_BUILD_START",binding};
  const start=starts.length?starts.at(-1).index:0,errors=[];
  for(const l of lines.slice(start,e.index+1)){
    const m=l.match(/\berror:\s+([^\r\n]+?\.lean):(\d+):(\d+):\s*(.*)$/);
    if(!m)continue;
    const unknown=m[4].match(/Unknown (?:identifier|constant)\s+[`'‘"]?([\p{L}\p{N}\p{M}_'.!?]+)/iu);
    const rule=unknown&&RULES.find(x=>x.from===unknown[1].replace(/['’]$/,""));
    let kind=rule?"KNOWN_REVERSE_RENAME":unknown?"UNRESOLVED_IDENTIFIER":/type mismatch|application type mismatch/i.test(m[4])?"TYPE_OR_COERCION":/unsolved goals/i.test(m[4])?"PROOF_GOAL":/parser|unexpected token|expected token/i.test(m[4])?"SYNTAX":"OTHER_LEAN_DIAGNOSTIC";
    errors.push({path:m[1],line:Number(m[2]),column:Number(m[3]),message:m[4],kind,suggestion:rule?{from:rule.from,to:rule.to,confidence:rule.confidence}:null});
  }
  return {classification:e.exit_code===0?"MATCHING_NATIVE_WORK_EXIT_ZERO_NOT_FINAL_CERTIFICATION":"MATCHING_NATIVE_TERMINAL_FAILURE",binding,phase:e.phase,exit_code:e.exit_code,errors};
}

function selfTest(){
  const assert=(cond,msg)=>{if(!cond)throw Error("self-test: "+msg);};
  let n=0;
  function test(label,f){f();n++;return label;}
  const labels=[];
  labels.push(test("conditional rewrite list heads",()=>{const s="theorem demo (h : p) : True := by\n  rw [ite_eq_left h, ← ite_eq_right h]\n";let a=transform("Demo.lean",s);assert(a.edits.length===2,"two edits");assert(a.after.includes("rw [if_pos h, ← if_neg h]"),"correct direction");}));
  labels.push(test("nested comments and strings preserved",()=>{const s='/- outer /- ite_eq_left -/ inner -/\n#check "ite_eq_right"\ntheorem demo : True := by\n  simp only [ite_eq_left h] -- ite_eq_right\n';let a=transform("D.lean",s);assert(a.edits.length===1&&a.after.includes("-- ite_eq_right")&&a.after.includes('"ite_eq_right"'),"preserve comments and strings");}));
  labels.push(test("declaration and binder protection",()=>{const s="theorem demo (ite_eq_left : True) : True := by\n  rw [ite_eq_left]\n";let a=transform("D.lean",s);assert(a.edits.length===0&&a.review.length===2,"shadow guard");}));
  labels.push(test("source-reviewed rules require opt in",()=>{const s="theorem demo : True := by\n  rw [Nat.div_eq_ite, dite_eq_left h]\n";assert(transform("D.lean",s).edits.length===0,"default guarded");let a=transform("D.lean",s,true);assert(a.edits.length===2&&a.after.includes("Nat.div_eq, dif_pos"),"explicit opt in");}));
  labels.push(test("qualified and extended identifiers",()=>{const s="theorem demo : True := by\n  rw [X.ite_eq_left, ite_eq_left_extra, ite_eq_left' h]\n";assert(transform("D.lean",s).edits.length===0,"exact token matches only");}));
  labels.push(test("nested non-head terms reviewed",()=>{const s="theorem demo : True := by\n  rw [f (ite_eq_left h)]\n";assert(transform("D.lean",s).review.length===1&&transform("D.lean",s).edits.length===0,"nested term review");}));
  labels.push(test("raw strings and quoted identifiers",()=>{const s='def x := r#"ite_eq_left"#\ndef «unrelated» := 0\ntheorem t : True := by\n  rw [ite_eq_left h]\n';assert(transform("D.lean",s).edits.length===1,"raw/quoted masking");}));
  labels.push(test("quoted name collision",()=>{const s="def «ite_eq_left» := 0\ntheorem t : True := by\n  rw [ite_eq_left h]\n";assert(transform("D.lean",s).edits.length===0,"quoted shadow");}));
  labels.push(test("quotation guard",()=>{const s="def x := `foo\ntheorem t : True := by\n  rw [ite_eq_left h]\n";assert(transform("D.lean",s).edits.length===0,"metaprogramming guard");}));
  labels.push(test("scoped Circle recipe",()=>{const s="theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=\n  NNReal.coe_eq_one.mp (by simp)\n";let a=transform("OddZeta/PNT/Fourier.lean",s);assert(a.edits.length===1&&a.after.includes("exact Circle.norm_coe z"),"native recipe");assert(transform("Other.lean",s).edits.length===0,"path guard");assert(transform("OddZeta/PNT/Fourier.lean",a.after).edits.length===0,"idempotence");}));
  labels.push(test("CRLF unchanged outside edits",()=>{const s="theorem t : True := by\r\n  rw [ite_eq_left h]\r\n";let a=transform("D.lean",s);assert(a.after==="theorem t : True := by\r\n  rw [if_pos h]\r\n","preserve CRLF");}));
  labels.push(test("alias discovery is review only",()=>{const a=sourceCatalog("Core.lean","theorem if_pos (h : p) : p := h\n");const b=sourceCatalog("Core.lean",'theorem ite_eq_left (h : p) : p := h\n@[deprecated ite_eq_left (since := "2026-07-21")]\ntheorem if_pos (h : p) : p := ite_eq_left h\n');const c=compareCatalogs({"Core.lean":a},{"Core.lean":b});assert(c.candidates.length===1&&c.candidates[0].from==="ite_eq_left"&&c.candidates[0].to==="if_pos","reverse alias");}));
  labels.push(test("native diagnostics exact binding",()=>{const b={request_id:"req",source_repo:"r",source_commit:"c",package_dir:"port-base",target:"+A:leanArts",slot:"01",github_run_id:"1",github_run_attempt:"1"};let l="LEANER_TEST "+JSON.stringify({...b,event:"running",phase:"build"})+"\nerror: OddZeta/A.lean:5:2: Unknown identifier `ite_eq_left`\nLEANER_TEST "+JSON.stringify({...b,event:"finished",phase:"build",exit_code:1});let d=diagnoseLog(l,b);assert(d.errors[0].suggestion.to==="if_pos","known diagnostic");assert(diagnoseLog(l,{...b,slot:"02"}).classification.startsWith("UNKNOWN"),"wrong worker rejected");}));
  return {tests:n,labels};
}

function readUtf8(file){return new TextDecoder("utf-8",{fatal:true,ignoreBOM:true}).decode(fs.readFileSync(file));}

function leanFiles(root){
  const base=fs.realpathSync(root);
  if(!fs.statSync(base).isDirectory())throw Error("Not a directory: "+root);
  const result=[],skipped=[];
  const visit=dir=>{
    for(const e of fs.readdirSync(dir,{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name))){
      const p=path.join(dir,e.name),rel=path.relative(base,p).split(path.sep).join("/");
      if(e.isSymbolicLink()){skipped.push(rel);continue;}
      if(e.isDirectory()){
        if(e.name.startsWith(".")||["node_modules","build","stage0"].includes(e.name)){skipped.push(rel);continue;}
        visit(p);
      }else if(e.isFile()&&e.name.endsWith(".lean"))result.push({path:rel,file:p});
    }
  };
  visit(base);return {base,files:result,skipped};
}

function scanTree(root,includeSource){
  const inv=leanFiles(root),changes=[],reviews=[],watchSummary=Object.create(null),issues=[];
  let autoEdits=0,reviewCount=0,watchCount=0;
  for(const f of inv.files){
    const before=readUtf8(f.file),a=transform(f.path,before,includeSource);
    if(a.edits.length){changes.push({path:f.path,before,after:a.after,edits:a.edits});autoEdits+=a.edits.length;}
    if(a.review.length||a.watch.length||a.issues.length)reviews.push({path:f.path,review:a.review,watch:a.watch,issues:a.issues});
    reviewCount+=a.review.length;watchCount+=a.watch.length;
    for(const w of a.watch)watchSummary[w.name]=(watchSummary[w.name]||0)+1;
    if(a.issues.length)issues.push({path:f.path,issues:a.issues});
  }
  return {schema:SCHEMA,pin:PIN,sourceReviewed:includeSource,classification:"STATIC_CANDIDATE_NOT_NATIVE_VERIFIED",filesScanned:inv.files.length,skipped:inv.skipped,summary:{changedFiles:changes.length,autoEdits,manualReviewHits:reviewCount,watchCount,watchSummary,lexicalIssueFiles:issues.length},changes,reviews};
}

function resolveExisting(root,rel){
  if(typeof rel!=="string"||!rel.endsWith(".lean")||rel.includes("\\")||rel.startsWith("/")||rel.split("/").some(x=>!x||x==="."||x===".."||x.includes(":")))throw Error("Unsafe path: "+rel);
  const base=fs.realpathSync(root);let p=base;
  for(const part of rel.split("/")){p=path.join(p,part);if(fs.lstatSync(p).isSymbolicLink())throw Error("Symlink in planned path: "+rel);}
  if(!fs.statSync(p).isFile())throw Error("Not a regular Lean file: "+rel);
  if(!path.resolve(p).startsWith(base+path.sep))throw Error("Path outside root: "+rel);
  return p;
}

function stagePlan(root,plan,out){
  if(!plan||plan.schema!==SCHEMA||JSON.stringify(plan.pin)!==JSON.stringify(PIN)||typeof plan.sourceReviewed!=="boolean"||!Array.isArray(plan.changes))throw Error("Invalid or incompatible porter plan");
  const unique=new Set(),staged=[];
  for(const c of plan.changes){
    if(unique.has(c.path))throw Error("Duplicate planned file: "+c.path);
    unique.add(c.path);
    const before=readUtf8(resolveExisting(root,c.path));
    if(before!==c.before)throw Error("Source changed since scan: "+c.path);
    const a=transform(c.path,before,plan.sourceReviewed);
    if(!a.edits.length||a.after!==c.after||JSON.stringify(a.edits)!==JSON.stringify(c.edits))throw Error("Plan does not reproduce current approved rules: "+c.path);
    staged.push({path:c.path,after:a.after});
  }
  const dest=path.resolve(out);
  if(fs.existsSync(dest))throw Error("Stage directory already exists: "+dest);
  fs.mkdirSync(dest,{recursive:false});
  try {
    for(const c of staged){
      const p=path.join(dest,...c.path.split("/"));
      fs.mkdirSync(path.dirname(p),{recursive:true});
      fs.writeFileSync(p,c.after,{encoding:"utf8",flag:"wx"});
      if(readUtf8(p)!==c.after)throw Error("Stage readback mismatch: "+c.path);
    }
    const receipt={schema:"lean-backporter-stage-v1",classification:"STAGED_SOURCE_ONLY_NOT_COMPILED",files:staged.map(x=>x.path),sourceModified:false,pin:PIN};
    fs.writeFileSync(path.join(dest,"PORT_STAGE_RECEIPT.json"),JSON.stringify(receipt,null,2)+"\n",{flag:"wx"});
    return receipt;
  }catch(e){fs.rmSync(dest,{recursive:true,force:true});throw e;}
}

function catalogTree(root){
  const a=leanFiles(root),catalog=Object.create(null);
  for(const f of a.files)catalog[f.path]=sourceCatalog(f.path,readUtf8(f.file));
  return {catalog,skipped:a.skipped};
}

function writeJson(file,value){fs.writeFileSync(file,JSON.stringify(value,null,2)+"\n",{encoding:"utf8",flag:"wx"});}

function main(argv){
  const [cmd,...args]=argv;
  if(!cmd||cmd==="help"||cmd==="--help"){
    console.log("Lean backporter: 4.35.0-rc3 -> 4.33.0; static source tool only\n"+
      "  self-test\n  rules\n  scan ROOT [--source-reviewed] [--out NEW_PLAN.json]\n"+
      "  stage ROOT PLAN.json NEW_DIRECTORY\n  compare OLD_SOURCE_ROOT NEW_SOURCE_ROOT [--out NEW_REPORT.json]\n"+
      "  diagnose SAVED_LOG EXACT_BINDING.json [--out NEW_REPORT.json]\n"+
      "No Lean, Lake, Git, network, hashing, in-place source edits, or scheduler operations.");
    return;
  }
  if(cmd==="self-test"&&args.length===0){console.log(JSON.stringify(selfTest(),null,2));return;}
  if(cmd==="rules"&&args.length===0){console.log(JSON.stringify({pin:PIN,rules:RULES,watch:WATCH,scopedRecipe:"CIRCLE_NNNORM_433"},null,2));return;}
  const pos=[];let out=null,includeSource=false;
  for(let i=0;i<args.length;i++){
    if(args[i]==="--out"){if(out!==null||i+1>=args.length)throw Error("One --out file required");out=args[++i];}
    else if(args[i]==="--source-reviewed")includeSource=true;
    else if(args[i].startsWith("--"))throw Error("Unknown flag: "+args[i]);
    else pos.push(args[i]);
  }
  let report,summary;
  if(cmd==="scan"&&pos.length===1){report=scanTree(pos[0],includeSource);summary={classification:report.classification,filesScanned:report.filesScanned,...report.summary,changedPaths:report.changes.map(x=>x.path)};}
  else if(cmd==="stage"&&pos.length===3&&out===null&&!includeSource){console.log(JSON.stringify(stagePlan(pos[0],JSON.parse(readUtf8(pos[1])),pos[2]),null,2));return;}
  else if(cmd==="compare"&&pos.length===2&&!includeSource){const a=catalogTree(pos[0]),b=catalogTree(pos[1]);report={classification:"STATIC_LIBRARY_COMPARISON_REVIEW_ONLY",pin:PIN,pinIdentityVerifiedByTool:false,oldSkipped:a.skipped,newSkipped:b.skipped,...compareCatalogs(a.catalog,b.catalog)};summary={classification:report.classification,oldFileCount:report.oldFileCount,newFileCount:report.newFileCount,aliasCandidates:report.candidates.length,addedFiles:report.addedFiles.length,removedFiles:report.removedFiles.length,changedImports:report.changedImports.length,firstLineHeaderChanges:report.headerChanges.length};}
  else if(cmd==="diagnose"&&pos.length===2&&!includeSource){report=diagnoseLog(readUtf8(pos[0]),JSON.parse(readUtf8(pos[1])));summary=report;}
  else throw Error("Invalid command or arguments; use --help");
  if(out!==null){writeJson(out,report);console.log(JSON.stringify({...summary,reportFile:path.resolve(out)},null,2));}
  else if(cmd==="scan")console.log(JSON.stringify(summary,null,2));
  else console.log(JSON.stringify(report,null,2));
}

try { main(process.argv.slice(2)); } catch (e) { console.error('PORTER_SAFE_STOP: '+e.message); process.exitCode=1; }
