import BlendAudit.LooseRun
/-! `lake env lean --run CheckLoose.lean plan sample bunch` evaluates `BlendAudit.Setup.bunchRuling` in exact arithmetic; `bunch_rank` and `bunch_precision` say what an accepted
file proves for samples drawn in bunches. The plan and the sample have the form that `CheckDesign.lean` describes. The third file holds the largest number `B` of households in a
bunch, a fraction `ρ` with `ρ ^ B` at least `exp (-1)`, and the error `δ`, which must be the one of the plan. -/
open BlendAudit

def parse (s : String) : ℚ :=
  match s.splitOn "/" with
  | [a, b] => (a.toInt! : ℚ) / (b.toInt! : ℚ)
  | _ => (s.toInt! : ℚ)

def words (f : String) : IO (Array String) := do
  return (((← IO.FS.readFile f).split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "") |>.toArray

def readSample {Z : ℕ} (hZ : 0 < Z) (x : Array String) (start cells C : ℕ) : IO (Option (Array (Array (List (Pack Z))))) := do
  let mut out : Array (Array (List (Pack Z))) := #[]
  let mut i := start
  for _ in [0:cells] do
    let mut shelf := #[]
    for _ in [0:C + 1] do
      if x.size ≤ i then return none
      let c := x[i]!.toNat!; i := i + 1
      let mut l : List (Pack Z) := []
      for _ in [0:c] do
        if x.size ≤ i then return none
        let m := x[i]!.toNat!; i := i + 1
        if x.size < i + m then return none
        let mut u : Pack Z := []
        for s in [0:m] do
          let y := x[i + s]!.toNat!
          u := (⟨y % Z, Nat.mod_lt _ hZ⟩, y / Z) :: u
        l := u :: l
        i := i + m
      shelf := shelf.push l
    out := out.push shelf
  return if i = x.size then some out else none

def main (args : List String) : IO UInt32 := do
  let p := (← words args[0]!).map parse
  let z := (← words args[2]!).map parse
  if z.size ≠ 3 || z[2]! ≠ p[3]! then IO.println "malformed bunch file"; return 1
  let B : ℕ := z[0]!.num.toNat; let ρ := z[1]!
  let nat (i : ℕ) : ℕ := (p[i]!).num.toNat
  let metric := nat 0; let k := nat 1; let q := nat 2; let R := q * q; let δ := p[3]!; let C := nat 4; let m := nat 14
  let J := if metric = 1 then q + q else 0
  let pairs := k * (k - 1) / 2; let Z := R + R
  let o₁ := 17 + (C + 1); let o₂ := o₁ + 4 * J; let o₃ := o₂ + 16 * pairs; let o₄ := o₃ + 8 * k; let o₅ := o₄ + 3 * J * k
  let o₆ := o₅ + m * Z; let o₇ := o₆ + 2 * m; let o₈ := o₇ + k * m; let o₉ := o₈ + 3 * m * k
  if p.size ≠ o₉ + 6 * k then IO.println "malformed plan"; return 1
  let knobs : Array Knob := Array.ofFn (n := 2 * pairs) fun i =>
    let o := o₂ + 8 * i.val
    ⟨p[o]!, p[o + 1]!, p[o + 2]!, p[o + 3]!, p[o + 4]!, p[o + 5]!, p[o + 6]!, nat (o + 7)⟩
  -- place of the pair g < h in the row (0,1), (0,2), …, (1,2), …
  let P : Bool → Fin k → Fin k → Knob := fun e g h =>
    knobs.getD ((if e then pairs else 0) + g.val * k - g.val * (g.val + 1) / 2 + h.val - g.val - 1) ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let G : Bool → Fin k → Gate := fun e g =>
    let o := o₃ + 4 * ((if e then k else 0) + g.val)
    ⟨p[o]!, p[o + 1]!, p[o + 2]!, nat (o + 3)⟩
  let gate (o : ℕ) : Gate := ⟨0, p[o]!, p[o + 1]!, nat (o + 2)⟩
  let H (j : ℕ) (g : Fin k) : Gate := gate (o₄ + 3 * (j * k + g.val))
  let outline (J : ℕ) : Outline k J :=
    ⟨C, fun j => p[17 + j]!, p[5]!, nat 6, nat 7, nat 8, nat 9, fun e => if e then p[11]! else p[10]!, P, G, fun j => H j.val⟩
  let lens : Lens k m (R + R) :=
    { w := nat 15
      φ := fun i v => (p[o₅ + i.val * Z + v.val]!).num
      z := fun e i => (p[o₆ + (if e then m else 0) + i.val]!).num
      Λ := nat 16
      ref := fun g i => p[o₇ + g.val * m + i.val]!
      U := fun i g => gate (o₈ + 3 * (i.val * k + g.val))
      W := fun e g => gate (o₉ + 3 * ((if e then k else 0) + g.val)) }
  if hR : 0 < R then
    let hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [R, h] at hR
    let x ← words args[1]!
    let some rolls ← readSample (Z := R + R) (by omega) x (1 + k * k + 2 * k) k C | IO.println "malformed sample"; return 1
    let r := parse x[0]!
    let cert : Array ℚ := (Array.range (k * k + 2 * k)).map fun i => parse x[1 + i]!
    let D : Fin k → Bool → Shelf (R + R) := fun g o => let a := rolls.getD g.val #[]; fun j => if o then a.getD j [] else []
    let L : Fin k → Fin k → ℚ := fun i r => cert[i.val * k + r.val]!
    let e : Fin k → ℚ := fun r => cert[k * k + r.val]!
    let ς : Fin k → ℚ := fun r => cert[k * k + k + r.val]!
    -- values of the scores by kind; for average precision the values run from the highest score down
    let turn (n v : ℕ) : Fin q := ⟨(if metric = 1 then n - 1 - v else v) % q, Nat.mod_lt _ hq⟩
    let a : Fin R → Fin q := fun z => turn (nat 12) (z.val / q)
    let b : Fin R → Fin q := fun z => turn (nat 13) (z.val % q)
    let slope (s : ℕ) : Slope q := let v (c : ℕ) : Fin q → ℚ := fun i => p[o₁ + 4 * (s * q + i.val) + c]!; ⟨v 0, v 1, v 2, v 3⟩
    let good := metric ≠ 1 || (decide (∀ i, 0 < (slope 0).c i ∧ 0 < (slope 0).f i) && decide (∀ i, 0 < (slope 1).c i ∧ 0 < (slope 1).f i))
    let ok := decide (0 < B) && if metric = 1 then ((outline (q + q)).precision (slope 0) (slope 1) a b).bunchRuling lens.glass δ ρ B D r L e ς
      else ((outline 0).rank a b).bunchRuling lens.glass δ ρ B D r L e ς
    let sizes := (List.finRange k).map fun g => (List.range (C + 1)).foldl (fun s j => s + (D g true j).length) 0
    let bound := (1 - r) * p[10]! + r * p[11]!
    IO.println s!"{if metric = 1 then "average precision" else "AUROC"}, {k} groups, {sizes.sum} households, weight up to {p[5]!}, weights off by {p[6]!}/{p[7]!}, error {δ}, bunches of at most {B}: bound {bound} {if ok && good then "ACCEPTED" else "REJECTED"}"
    return if ok && good then 0 else 1
  else return 1
