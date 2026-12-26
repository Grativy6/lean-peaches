import {readFileSync} from "node:fs";
import {check} from "./check.js";
const cases=JSON.parse(readFileSync(0,"utf8"));
console.log(JSON.stringify(cases.map(({A,B,roots,parents})=>check({
  answers_match:A===B, roots,
  links:Object.entries(parents).map(([child,sources])=>({child,sources}))
}))));
