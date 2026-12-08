import ThreeCases
import Lean.Util.FoldConsts
open Lean Elab Command

/-- Walk elaborated types and proof bodies, including opaque proof values. Upstream
modules predate these project declarations and cannot reference them. -/
elab "#release_deps " target:ident : command => do
  let env ← getEnv
  let mods := (← IO.FS.readFile "modules.txt").splitOn "\n"
  let modOf := fun (n : Name) => do
    let i ← env.getModuleIdxFor? n
    env.header.moduleNames[i.toNat]?
  let mut todo := [target.getId]
  let mut seen : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some m := modOf n | continue
    unless mods.contains m.toString do continue
    let some ci := env.find? n | throwError "unknown declaration {n}"
    IO.println s!"{target.getId}\t{m}\t{n}"
    todo := ci.getUsedConstantsAsSet.toList ++ todo
#release_deps ThreeCases.exact14
#release_deps ExactValues.exact_L22
#release_deps ExactValues.exact_L32
