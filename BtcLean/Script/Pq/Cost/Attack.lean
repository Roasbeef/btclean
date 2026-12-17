import BtcLean.Script.Pq.Cost.Platform
import BtcLean.Script.Pq.Cost.Commitment
import BtcLean.Script.Pq.Cost.Worst

/-!
  # The slowest block a leaf version allows

  `attackOps` lists the fragments an attacker repeats, with the weight,
  charge and time of each under a set of rules on a machine. `worst` solves
  the resulting linear program: with two limits, some optimum uses at most
  two fragments, so it is enough to look at each fragment alone and at each
  pair that uses up both limits.

  `worst` is a search and nothing is proved about it. `certifies` checks a
  pair of prices against every fragment, and `time_le_of_certifies` turns a
  successful check into a bound on every block built from those fragments.

  The list of fragments is the model's assumption. A fragment that is not in
  it is not bounded.
-/

namespace BtcLean.Script.Pq.Cost

/-- The weight limit of a block. -/
def blockWeight : Nat := 4_000_000

/-- The weight of an input's 41 non-witness bytes. -/
def inputBase : Nat := 164

/-- The bytes of the length prefix of a witness item. -/
def prefixSize (n : Nat) : Nat := if n < 253 then 1 else 3

/-- A repeated signature check. A signature that may be duplicated is
checked again by `2DUP CHECKSIGVERIFY`, two bytes. One that may not, or
whose repeats a cache answers, is brought afresh each time and checked with
`TUCK CHECKSIGVERIFY`. Every check hashes its own signature message. -/
def checkOp (r : Rules) (p : Platform) (name : String) (signature price time : Nat) : Op where
  name := name
  weight := if signature ≤ r.copyLimit ∧ ¬ r.signatureCache then 2
    else prefixSize signature + signature + 2
  charge := price * unitsPerWeight
  time := sighashCompressions * p.sha256 + time

/-- The time to copy an element of `n` bytes and drop it. -/
def Platform.copy (p : Platform) (n : Nat) : Nat := p.copyBase + p.copyKilobyte * n / 1000

/-- The time to test an element of `n` bytes for truth. -/
def Platform.scan (p : Platform) (n : Nat) : Nat := p.scanBase + p.scanKilobyte * n / 1000

/-- `IFDUP` on a false element: one copy and one scan, and the stack is left
as it was. -/
def testOp (r : Rules) (p : Platform) : Op where
  name := s!"IFDUP of false, {r.testLimit} bytes"
  weight := 1
  charge := 2 * r.testLimit * r.touchByte
  time := p.copy r.testLimit + p.scan r.testLimit

/-- `2ROT`, which writes two elements back to the stack it took them from.
Bitcoin Core copies each twice. No other opcode that moves elements copies
as much for its one byte. -/
def moveOp (r : Rules) (p : Platform) (n : Nat) : Op where
  name := s!"2ROT of {n} bytes"
  weight := 1
  charge := 2 * n * r.touchByte
  time := 4 * p.copy n

/-- `3DUP` and three times hash and drop, seven bytes for three hashes of
the largest element that may be duplicated. Bitcoin Core makes two copies of
an element it duplicates, one to read it and one to push it. -/
def hashOp (r : Rules) (p : Platform) (name : String) (compression : Nat) : Op where
  name := name
  weight := 7
  charge := 3 * (sha256Blocks r.copyLimit * r.hashBlock + r.copyLimit * r.touchByte)
  time := 3 * (sha256Blocks r.copyLimit * compression + 2 * p.copy r.copyLimit)

/-- An input that only opens a merkle-root output: 164 units outside the
witness, the item count, a one-byte script and a proof. Nothing is charged
for it. -/
def openOp (p : Platform) (depth : Nat) : Op where
  name := s!"merkle-root input, depth {depth}"
  weight := inputBase + 1 + 2 + prefixSize (1 + 32 * depth) + (1 + 32 * depth)
  charge := 0
  time := openCompressions 1 depth * p.sha256

/-- The fragments an attacker may repeat: in a leaf, and whole inputs that
do nothing but open an output. -/
def attackOps (r : Rules) (p : Platform) : List Op :=
  [checkOp r p "BIP340 check" 65 r.schnorr p.schnorr]
  ++ (r.p521.map fun c => checkOp r p "P-521 check" 133 c p.p521).toList
  ++ (r.stateful.map fun c => [1, 255].map fun d =>
      checkOp r p s!"SHRINCS stateful check, depth {d}" (statefulSize d + 1) (c d)
        (statefulCompressions d * p.sha256)).getD []
  ++ (r.stateless.map fun c => checkOp r p "SHRINCS stateless check" 5778 c
      (statelessCompressions * p.sha256)).toList
  ++ [hashOp r p s!"RIPEMD160 of {r.copyLimit} bytes" p.ripemd160,
    hashOp r p s!"SHA256 of {r.copyLimit} bytes" p.sha256,
    { name := s!"IFDUP VERIFY of {r.copyLimit} bytes"
      weight := 2
      charge := 3 * r.copyLimit * r.touchByte
      time := 2 * p.scan r.copyLimit + 2 * p.copy r.copyLimit },
    { name := "DUP DROP", weight := 2, charge := 20 * r.touchByte, time := 2 * p.copy 20 },
    testOp r p, moveOp r p 20, moveOp r p r.maxElement,
    { name := "ROLL of 998 elements", weight := 3, charge := 997 * r.rollEntry, time := p.roll },
    openOp p 0, openOp p 128]

/-- The slowest block: the best fragment alone, or the best pair that uses
up both limits. -/
def worst (ops : List Op) : Worst :=
  let budget : Rat := unitsPerWeight
  let single : List Worst := ops.map fun o =>
    let n : Rat := 1 / max (o.weight : Rat) (o.charge / budget)
    ⟨n * o.time, [(o.name, n)]⟩
  let pairs : List Worst := ops.flatMap fun a => ops.filterMap fun b =>
    let ca : Rat := a.charge / budget
    let cb : Rat := b.charge / budget
    if (a.weight : Rat) < ca ∧ cb < b.weight then
      let det := ca * b.weight - cb * a.weight
      let x := (b.weight - cb) / det
      let y := (ca - a.weight) / det
      some ⟨x * a.time + y * b.time, [(a.name, x), (b.name, y)]⟩
    else none
  (single ++ pairs).foldl (fun (m o : Worst) => if m.rate < o.rate then o else m) ⟨0, []⟩

/-- Whether prices cover every fragment: `y` picoseconds per weight unit and
`z` per 10,000 budget units. -/
def certifies (ops : List Op) (y z : Nat) : Bool :=
  ops.all fun o => unitsPerWeight * o.time ≤ y * unitsPerWeight * o.weight + z * o.charge

/-- The cheapest prices found that cover every fragment: those at which the
best fragment, or both fragments of the best pair, cost exactly their time,
rounded up. Like `worst` this is a search; `certifies` is the check. -/
def prices (ops : List Op) : Option (Nat × Nat) :=
  let up (q : Rat) : Nat := q.ceil.toNat
  let single := ops.flatMap fun o =>
    [(up (o.time / o.weight), 0)] ++
      if o.charge = 0 then [] else [(0, up (o.time * unitsPerWeight / o.charge))]
  let pairs := ops.flatMap fun a => ops.filterMap fun b =>
    let ca : Rat := a.charge / unitsPerWeight
    let cb : Rat := b.charge / unitsPerWeight
    let det := ca * b.weight - cb * a.weight
    if det ≤ 0 then none
    else some (up ((ca * b.time - cb * a.time) / det),
      up ((b.weight * a.time - a.weight * b.time) / det))
  ((single ++ pairs).filter fun (y, z) => certifies ops y z).foldl
    (fun m q => match m with
      | none => some q
      | some p => if q.1 + q.2 < p.1 + p.2 then some q else m) none

/-- Prices that cover every fragment bound every block made of them: within
the block weight, and charged no more than that weight buys, it takes at
most `(y + z)` picoseconds per weight unit. -/
theorem time_le_of_certifies {ops block : List Op} {y z : Nat} (h : certifies ops y z = true)
    (hmem : ∀ o ∈ block, o ∈ ops) (hweight : (block.map Op.weight).sum ≤ blockWeight)
    (hcharge : (block.map Op.charge).sum ≤ blockWeight * unitsPerWeight) :
    (block.map Op.time).sum ≤ (y + z) * blockWeight := by
  have hprice : ∀ o ∈ block,
      unitsPerWeight * o.time ≤ y * unitsPerWeight * o.weight + z * o.charge := fun o ho => by
    simpa using List.all_eq_true.mp h o (hmem o ho)
  have := time_le_of_prices hprice hweight hcharge
  simp only [unitsPerWeight, blockWeight] at this ⊢
  omega

end BtcLean.Script.Pq.Cost
