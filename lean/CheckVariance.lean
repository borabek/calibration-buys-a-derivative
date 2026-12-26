import BlendAudit.VarianceCertificate
/-! `lake env lean --run CheckVariance.lean plan sample` evaluates `BlendAudit.Fits` and `BlendAudit.accepts` in exact
arithmetic. Plan: groups, levels, `δ`, `t₀`, `t₁`, sizes of the two halves by group, then for each end point and each pair
`g ≤ h` the numbers `θ ζ a₁ a₂ α β κ s l`. Sample: `r`, then by group and half the positives and negatives of each kind (a
kind is a level of `A` and a level of `B`), then `L`, `N`, `d`. -/
open BlendAudit

def parse (s : String) : ℚ :=
  match s.splitOn "/" with
  | [a, b] => (a.toInt! : ℚ) / (b.toInt! : ℚ)
  | _ => (s.toInt! : ℚ)

def load (f : String) : IO (Array ℚ) := do
  return ((((← IO.FS.readFile f).split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "")).map parse |>.toArray

def main (args : List String) : IO UInt32 := do
  let p ← load args[0]!
  let x ← load args[1]!
  let k := p[0]!.num.toNat; let q := p[1]!.num.toNat; let R := q * q; let δ := p[2]!
  let pairs := k * (k + 1) / 2
  if p.size ≠ 5 + 2 * k + 18 * pairs ∨ x.size ≠ 1 + 4 * k * R + 2 * k * k + k then IO.println "malformed file"; return 1
  let t : Bool → ℚ := fun e => if e then p[4]! else p[3]!
  let size : Fin k → Bool → ℕ := fun g c => (p[5 + 2 * g.val + (if c then 0 else 1)]!).num.toNat
  let dials : Array Dial := Array.ofFn (n := 2 * pairs) fun i =>
    let o := 5 + 2 * k + 9 * i.val
    ⟨p[o]!, p[o + 1]!, p[o + 2]!, p[o + 3]!, p[o + 4]!, p[o + 5]!, p[o + 6]!, p[o + 7]!, p[o + 8]!.num.toNat⟩
  let zero : Dial := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let P : Bool → Fin k → Fin k → Dial := fun e g h =>
    dials.getD ((if e then pairs else 0) + g.val * k - g.val * (g.val - 1) / 2 + h.val - g.val) zero
  if hq : 0 < q then
    let a : Fin R → Fin q := fun z => ⟨z.val / q, Nat.div_lt_of_lt_mul z.isLt⟩
    let b : Fin R → Fin q := fun z => ⟨z.val % q, Nat.mod_lt _ hq⟩
    let T : Fin k → Bool → Fin R → Bool → ℚ := fun g c z o =>
      x[1 + ((g.val * 2 + (if c then 0 else 1)) * 2 + (if o then 0 else 1)) * R + z.val]!
    let o := 1 + 4 * k * R
    let sizes := decide (∀ g c, ∑ z, (T g c z true + T g c z false) = size g c)
    let fits := decide (Fits size t P δ)
    let ok := accepts a b T size t P x[0]! (fun i r => x[o + i.val * k + r.val]!) (fun i j => x[o + k * k + i.val * k + j.val]!)
      (fun r => x[o + 2 * k * k + r.val]!)
    let bound := (1 - x[0]!) * t false + x[0]! * t true
    IO.println s!"{k} groups, {q} levels, error {δ}: plan {if fits then "fits" else "DOES NOT FIT"}, sizes {if sizes then "agree" else "DISAGREE"}, bound {bound} {if ok then "accepted" else "REJECTED"}"
    return if ok && fits && sizes then 0 else 1
  else return 1
