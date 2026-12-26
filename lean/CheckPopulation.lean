import BlendAudit.PopulationCertificate
/-! `lake env lean --run CheckPopulation.lean file` reads a certificate and evaluates `BlendAudit.Certifies` in exact
arithmetic. File: groups, levels, `l`, `t`, group sizes, positives and negatives of `A`, of `B`, then `L`, `N`, `d`. -/
open BlendAudit

def parse (s : String) : ℚ :=
  match s.splitOn "/" with
  | [a, b] => (a.toInt! : ℚ) / (b.toInt! : ℚ)
  | _ => (s.toInt! : ℚ)

def main (args : List String) : IO UInt32 := do
  let x := (((← IO.FS.readFile args.head!).split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "")
    |>.map parse |>.toArray
  let k := x[0]!.num.toNat; let q := x[1]!.num.toNat; let l := x[2]!; let t := x[3]!
  if x.size ≠ 4 + k + 4 * k * q + 2 * k * k + k then IO.println "malformed file"; return 1
  let size : Fin k → ℕ := fun i => x[4 + i.val]!.num.toNat
  let tab (m : ℕ) : Fin k → Fin q → ℚ := fun i s => x[4 + k + m * k * q + i * q + s]!
  let o := 4 + k + 4 * k * q
  let ok := decide (Certifies ⟨tab 0, tab 1⟩ ⟨tab 2, tab 3⟩ size l t (fun i r => x[o + i * k + r]!)
    (fun i j => x[o + k * k + i * k + j]!) (fun r => x[o + 2 * k * k + r]!))
  IO.println s!"{k} groups, {q} levels, l = {l}, bound {t}: {if ok then "accepted" else "REJECTED"}"
  return if ok then 0 else 1
