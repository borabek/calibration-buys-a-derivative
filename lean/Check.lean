import BlendAudit.Certificate
/-! `lake env lean --run Check.lean file` reads a certificate and evaluates `BlendAudit.Accepts` in exact arithmetic. -/
open BlendAudit

def parse (s : String) : ℚ :=
  match s.splitOn "/" with
  | [a, b] => (a.toInt! : ℚ) / (b.toInt! : ℚ)
  | _ => (s.toInt! : ℚ)

def main (args : List String) : IO UInt32 := do
  let x := (((← IO.FS.readFile args.head!).split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "")
    |>.map parse |>.toArray
  let n := x[0]!.num.toNat; let q := x[1]!.num.toNat; let t := x[2]!
  if x.size ≠ 3 + 4 * n * q + 2 * n * n + n then IO.println "malformed file"; return 1
  let tab (k : ℕ) : Fin n → Fin q → ℚ := fun i l => x[3 + k * n * q + i * q + l]!
  let o := 3 + 4 * n * q
  let ok := decide (Accepts ⟨tab 0, tab 1⟩ ⟨tab 2, tab 3⟩ t (fun i r => x[o + i * n + r]!)
    (fun i j => x[o + n * n + i * n + j]!) (fun r => x[o + 2 * n * n + r]!))
  IO.println s!"{n} groups, {q} levels, bound {t}: {if ok then "accepted" else "REJECTED"}"
  return if ok then 0 else 1
