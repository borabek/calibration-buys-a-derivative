import BlendAudit.WeightedCheck
/-! `lake env lean --run CheckWeighted.lean plan sample` evaluates `BlendAudit.Suits` and `BlendAudit.licenses` in exact
arithmetic. Plan: groups, levels, `δ`, last weight class `C`, `top`, `t₀` and `t₁` as numerator and denominator, the edges of the
classes `0 … C`, numbers of households in the two halves by group, then for each end point and each pair `g ≤ h` the
numbers `θ ζ a₁ a₂ κ s Λ l`, then for each end point and group the numbers `m θ a l`. Sample: `r`, `L`, `d`, then by group,
half and class the number of lines and for each line its count, the number of members, and for each member the number
`kind + 2 R weight`, where `R` is added to the kind if the outcome is negative. -/
open BlendAudit

def parse (s : String) : ℚ :=
  match s.splitOn "/" with
  | [a, b] => (a.toInt! : ℚ) / (b.toInt! : ℚ)
  | _ => (s.toInt! : ℚ)

def load (f : String) : IO (Array String) := do
  return (((← IO.FS.readFile f).split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "") |>.toArray

def main (args : List String) : IO UInt32 := do
  let p := (← load args[0]!).map parse
  let x ← load args[1]!
  let k := p[0]!.num.toNat; let q := p[1]!.num.toNat; let R := q * q; let δ := p[2]!; let C := p[3]!.num.toNat; let top := p[4]!
  let pairs := k * (k + 1) / 2; let o₁ := 9 + (C + 1); let o₂ := o₁ + 2 * k; let o₃ := o₂ + 16 * pairs
  if p.size ≠ o₃ + 8 * k then IO.println "malformed plan"; return 1
  let num : Bool → ℤ := fun e => (if e then p[7]! else p[5]!).num
  let den : Bool → ℤ := fun e => (if e then p[8]! else p[6]!).num
  let edge : ℕ → ℕ := fun j => (p[9 + j]!).num.toNat
  let size : Fin k → Bool → ℕ := fun g c => (p[o₁ + 2 * g.val + (if c then 0 else 1)]!).num.toNat
  let knobs : Array Knob := Array.ofFn (n := 2 * pairs) fun i =>
    let o := o₂ + 8 * i.val
    ⟨p[o]!, p[o + 1]!, p[o + 2]!, p[o + 3]!, p[o + 4]!, p[o + 5]!, p[o + 6]!, p[o + 7]!.num.toNat⟩
  let P : Bool → Fin k → Fin k → Knob := fun e g h =>
    knobs.getD ((if e then pairs else 0) + g.val * k - g.val * (g.val - 1) / 2 + h.val - g.val) ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let G : Bool → Fin k → Gate := fun e g =>
    let o := o₃ + 4 * ((if e then k else 0) + g.val)
    ⟨p[o]!, p[o + 1]!, p[o + 2]!, p[o + 3]!.num.toNat⟩
  if hR : 0 < R then
    let hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [R, h] at hR
    let mut rolls : Array (Array (List (ℕ × Band R))) := #[]
    let mut i := 1 + k * k + k
    for _ in [0:2 * k] do
      let mut roll := #[]
      for _ in [0:C + 1] do
        let c := x[i]!.toNat!; i := i + 1
        let mut l : List (ℕ × Band R) := []
        for _ in [0:c] do
          let mut u : Band R := []
          let m := x[i + 1]!.toNat!
          for s in [0:m] do
            let y := x[i + 2 + s]!.toNat!
            let v := y % (2 * R)
            u := ((⟨v % R, Nat.mod_lt _ hR⟩, decide (v < R)), y / (2 * R)) :: u
          l := (x[i]!.toNat!, u) :: l
          i := i + 2 + m
        roll := roll.push l
      rolls := rolls.push roll
    if i ≠ x.size then IO.println "malformed sample"; return 1
    let r := parse x[0]!
    let cert : Array ℚ := (Array.range (k * k + k)).map fun i => parse x[1 + i]!
    let D : Fin k → Bool → Stock R := fun g o => let a := rolls.getD (2 * g.val + (if o then 0 else 1)) #[]; fun j => a.getD j []
    let a : Fin R → Fin q := fun z => ⟨z.val / q, Nat.div_lt_of_lt_mul z.isLt⟩
    let b : Fin R → Fin q := fun z => ⟨z.val % q, Nat.mod_lt _ hq⟩
    let t : Bool → ℚ := fun e => num e / den e
    let sizes := decide (∀ g c, ∑ j ∈ Finset.range (C + 1), (D g c j).foldl (fun s r => s + r.1) 0 = size g c)
    let fits := decide (Suits size top t P G δ)
    let ok := licenses a b C edge num den top size P G D r (fun i r => cert[i.val * k + r.val]!) (fun r => cert[k * k + r.val]!)
    let bound := (1 - r) * t false + r * t true
    let word (b : Bool) (y n : String) := if b then y else n
    IO.println s!"{k} groups, {q} levels, household weight up to {top}, error {δ}: plan {word fits "fits" "DOES NOT FIT"}, sizes {word sizes "agree" "DISAGREE"}, bound {bound} {word ok "accepted" "REJECTED"}"
    return if ok && fits && sizes then 0 else 1
  else return 1
