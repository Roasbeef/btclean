import BtcLean.Script.Pq.Cost

/-!
  # The validation cost model on measured machines

  The measured platforms, the rule sets under discussion, and the figures
  quoted from them. Every `#guard` and `example` runs when the file is
  elaborated, so a change to the model that moves a quoted figure fails the
  build. `report` prints the tables and `lake exe validation-cost` runs it.

  The timings were taken on 16 December 2026 on one core of an Apple M4 Max
  (macOS 27.2): libsecp256k1 0.7.1 for BIP340 and for SHA-256 in portable C,
  OpenSSL 4.1.0 for SHA-256 with the CPU's SHA instructions, RIPEMD-160 and
  the P-521 group equation with point decompression, Bitcoin Core's
  statements for the stack opcodes, and libp521 at
  `848ce8e` for P-521 in Go. Each is the median of 15 batches. They are one
  machine's, and the host was not idle.
-/

open BtcLean.Script.Pq.Cost

namespace Tests.ValidationCost

set_option linter.hashCommand false

/-- One M4 Max core with SHA-256 instructions and OpenSSL's P-521. -/
def m4 : Platform where
  name := "M4 Max, SHA-256 instructions, OpenSSL P-521"
  schnorr := 15_400_000
  tweak := 13_100_000
  p521 := 225_000_000
  sha256 := 21_200
  ripemd160 := 132_000
  copyBase := 17_500
  copyKilobyte := 12_000
  scanBase := 20_000
  scanKilobyte := 256_000
  roll := 700_000

/-- The same core without SHA-256 instructions. -/
def m4Portable : Platform :=
  { m4 with name := "M4 Max, portable SHA-256, OpenSSL P-521", sha256 := 115_000 }

/-- The same core with a P-521 verifier that takes eight BIP340
verifications. This is a target and was not measured. -/
def m4Target : Platform :=
  { m4Portable with name := "M4 Max, portable SHA-256, P-521 at 8x (target)"
                    p521 := 8 * m4.schnorr }

/-- BIP342 as deployed. -/
def today : Rules where
  name := "0xc0 today"
  schnorr := 50
  p521 := none
  stateful := none
  stateless := none
  maxElement := 520
  copyLimit := 520
  testLimit := 520
  signatureCache := false
  hashBlock := 0
  touchByte := 0
  rollEntry := 0

/-- Every check 50 units, and large elements may be duplicated. -/
def naive : Rules :=
  { today with
    name := "flat 50, 6000-byte DUP"
    p521 := some 50
    stateful := some fun _ => 50
    stateless := some 50
    maxElement := 6000
    copyLimit := 6000
    testLimit := 6000 }

/-- Every check 50 units, duplication capped at 520 bytes. -/
def flat : Rules :=
  { naive with name := "flat 50, 520-byte DUP", copyLimit := 520, testLimit := 520 }

/-- `flat` with a cache of verified signatures. -/
def flatCache : Rules := { flat with name := "flat 50, 520-byte DUP, sig cache"
                                     signatureCache := true }

/-- SHRINCS at its compression count and P-521 at a given price. -/
def priced (p521 : Nat) : Rules :=
  { flat with name := s!"work-priced, P-521 at {p521}", p521 := some p521
              stateful := some fun d => workCharge (statefulCompressions d)
              stateless := some (workCharge statelessCompressions) }

/-- `priced` with hashing, copying, scanning and rolling charged to the same
budget: 4,000 units per 64-byte block, which is one SHA-256 compression at
`workCharge`'s rate, 3 units per byte of each element an opcode writes or
tests for truth, and 48 per stack entry rolled. BIP440 has the last two rates
for copying and rolling. It charges less for hashing and for tests. -/
def unified (p521 : Nat) : Rules :=
  { priced p521 with
    name := s!"unified, P-521 at {p521}"
    hashBlock := 4000
    touchByte := 3
    rollEntry := 48 }

/-- The prices the model gives SHRINCS. -/
example : workCharge statelessCompressions = 1100 ∧ workCharge (statefulCompressions 1) = 101 ∧
    workCharge (statefulCompressions 255) = 201 := by decide

/-- A SHRINCS signature outweighs its own price at every depth, so one check
of it is always paid for by the bytes that carry it. -/
theorem stateful_self_funding : ∀ d < 256, 5 * workCharge (statefulCompressions d) ≤
    statefulSize d + 9 := by decide +kernel

/-- The same for the stateless signature. -/
theorem stateless_self_funding : 5 * workCharge statelessCompressions ≤
    BtcLean.Shrincs.shrincsSlSignatureSize := by decide

/-- The P-521 prices compared under `unified`. -/
def p521Prices : List Nat := [100, 150, 200, 250, 300, 317, 350, 400, 500, 731]

/-- Every rule set whose worst block the report prints. -/
def ruleSets : List Rules :=
  [today, naive, flat, flatCache, priced 100, priced 300, { priced 300 with
    name := "work-priced, P-521 at 300, sig cache", signatureCache := true },
   { priced 300 with name := "work-priced, P-521 at 300, IFDUP tests 6000 bytes"
                     testLimit := 6000 },
   priced 731, unified 300, unified 731]

/-- The spends the report prices. A 2-of-3 leaf is three keys with
`CHECKSIGADD`; a hybrid leaf checks one key of each scheme. -/
def shapes : List Shape :=
  [⟨"P-521 single", [133], 69, 1, 1, 0, 1⟩,
   ⟨"P-521 2-of-3", [0, 133, 133], 3 * 69 + 2, 1, 2, 0, 2⟩,
   ⟨"P-521 3-of-5", [0, 0, 133, 133, 133], 5 * 69 + 2, 1, 3, 0, 3⟩,
   ⟨"SHRINCS stateful, 1st", [statefulSize 1 + 1], 51, 1, 1, statefulCompressions 1, 0⟩,
   ⟨"SHRINCS stateful, 20th", [statefulSize 20 + 1], 51, 1, 1, statefulCompressions 20, 0⟩,
   ⟨"SHRINCS stateful, 255th", [statefulSize 255 + 1], 51, 1, 1, statefulCompressions 255, 0⟩,
   ⟨"SHRINCS stateless", [5778], 51, 1, 1, statelessCompressions, 0⟩,
   ⟨"SHRINCS stateful + P-521", [133, statefulSize 20 + 1], 51 + 69, 1, 2,
     statefulCompressions 20, 1⟩,
   ⟨"SHRINCS stateful 2-of-3", [0, statefulSize 20 + 1, statefulSize 20 + 1], 3 * 51 + 2, 1, 2,
     2 * statefulCompressions 20, 0⟩,
   ⟨"SHRINCS stateless 2-of-3", [0, 5778, 5778], 3 * 51 + 2, 1, 2, 2 * statelessCompressions, 0⟩,
   ⟨"stateless at 2,754 B (Yukon)", [2755], 51, 1, 1, 4121 * 2754 / 5024, 0⟩]

/-- A rational with two decimals. -/
def show2 (q : Rat) : String :=
  let n := (q * 100 + 1 / 2).floor.toNat
  let f := toString (n % 100)
  s!"{n / 100}.{if f.length = 1 then "0" ++ f else f}"

/-- The seconds a block takes at a rate in picoseconds per weight unit. -/
def seconds (rate : Rat) : Rat := rate * blockWeight / 1_000_000_000_000

/-- The certified bound on a block in picoseconds, if prices were found. -/
def bound (r : Rules) (p : Platform) : Option Nat :=
  (prices (attackOps r p)).map fun (y, z) => (y + z) * blockWeight

/-- Whether the certified bound is within a thousandth of the block found. -/
def tight (r : Rules) (p : Platform) : Bool :=
  match bound r p with
  | none => false
  | some b =>
    let found := (worst (attackOps r p)).rate * blockWeight
    found ≤ b ∧ b ≤ found * (1001 / 1000)

-- In every table the block found is the slowest one, to a thousandth.
#guard [m4, m4Portable, m4Target].all fun p =>
  (ruleSets ++ p521Prices.map unified).all fun r => tight r p

/-- A block of today's two slowest fragments. It leaves 1,300 weight units, in
weight and in budget, for the block's header and the transaction around them. -/
def todayBlock : List Op :=
  List.replicate 79_970 (checkOp today m4Portable "BIP340 check" 65 50 m4Portable.schnorr)
    ++ List.replicate 548_390 (hashOp today m4Portable "RIPEMD160 of 520 bytes" 132_000)

/-- The unified budget with a P-521 check at 300 units is no slower than
BIP342 is today, with the P-521 code that was measured: there is a block
BIP342 allows that takes longer than every block of the model's fragments
the new rules allow. -/
theorem unified_le_today :
    ((todayBlock.map Op.weight).sum ≤ blockWeight - 1300 ∧
      (todayBlock.map Op.charge).sum ≤ (blockWeight - 1300) * unitsPerWeight ∧
      ∀ o ∈ todayBlock, o ∈ attackOps today m4Portable) ∧
    ∀ block : List Op, (∀ o ∈ block, o ∈ attackOps (unified 300) m4Portable) →
      (block.map Op.weight).sum ≤ blockWeight →
      (block.map Op.charge).sum ≤ blockWeight * unitsPerWeight →
      (block.map Op.time).sum < (todayBlock.map Op.time).sum := by
  refine ⟨⟨?_, ?_, ?_⟩, fun block hmem hw hc => ?_⟩
  · simp only [todayBlock, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate_nat]
    decide
  · simp only [todayBlock, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate_nat]
    decide
  · intro o ho
    rcases List.mem_append.mp ho with h | h <;> rw [List.eq_of_mem_replicate h] <;>
      decide +kernel
  · have hcert : certifies (attackOps (unified 300) m4Portable) 61_947 751_121 = true := by
      decide +kernel
    refine (time_le_of_certifies hcert hmem hw hc).trans_lt ?_
    simp only [todayBlock, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate_nat]
    decide +kernel

/-- Print the worst block of every rule set on a machine. -/
def reportWorst (p : Platform) : IO Unit := do
  IO.println s!"\n## Worst block: {p.name}\n"
  IO.println "| Rules | seconds, one core | vs today | fragments (repeats per block) |"
  IO.println "|---|---:|---:|---|"
  let base := (worst (attackOps today p)).rate
  for r in ruleSets do
    let w := worst (attackOps r p)
    let mix := ", ".intercalate (w.mix.map fun (n, x) => s!"{n} ({(x * blockWeight).floor})")
    IO.println s!"| {r.name} | {show2 (seconds w.rate)} | {show2 (w.rate / base)}x | {mix} |"

/-- Print what each spend weighs, what it is charged, and what it pads. -/
def reportShapes (p521 : Nat) (p : Platform) : IO Unit := do
  IO.println s!"\n## Honest spends, P-521 at {p521} units ({p.name})\n"
  IO.println ("| 1-in-2-out spend | witness | payment WU | per block | charge | " ++
    "pad, grant 50 | pad, grant 164 | full block, s |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|"
  for s in shapes do
    let n := blockWeight / s.paymentWeight
    let t : Rat := n * ((s.compressions + s.checks * sighashCompressions
      + openCompressions s.script s.depth) * p.sha256 + s.p521 * p.p521)
    IO.println (s!"| {s.name} | {s.witness} | {s.paymentWeight} | {n} | {s.charge p521} | " ++
      s!"{s.padding p521 50} | {s.padding p521 164} | {show2 (t / 1_000_000_000_000)} |")

/-- Print the trade-off in the price of a P-521 check under `unified`: the
worst block at two verifier speeds, and the padding of each P-521 spend with
a grant of 50 and of 164 units per input. -/
def reportPrice : IO Unit := do
  IO.println "\n## The price of a P-521 check, unified budget\n"
  IO.println ("| Price | worst, OpenSSL today, s | vs 0xc0 | worst, 8x target, s | vs 0xc0 | " ++
    "pad at grant 50: 1-of-1 | 2-of-3 | 3-of-5 | pad at grant 164: 1-of-1 | 2-of-3 | 3-of-5 |")
  IO.println "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
  let base := (worst (attackOps today m4Portable)).rate
  for c in p521Prices do
    let a := (worst (attackOps (unified c) m4Portable)).rate
    let b := (worst (attackOps (unified c) m4Target)).rate
    let pads := [50, 164].flatMap fun g => (shapes.take 3).map fun s => toString (s.padding c g)
    IO.println (s!"| {c} | {show2 (seconds a)} | {show2 (a / base)}x | {show2 (seconds b)} | " ++
      s!"{show2 (b / base)}x | {" | ".intercalate pads} |")

/-- Print what opening an output costs by depth, against the same leaf in a
Taproot output, whose control block is 32 bytes longer. The last two columns
are the time of a block filled with inputs that do nothing else. -/
def reportOpen (p : Platform) : IO Unit := do
  IO.println s!"\n## Opening an output with a 51-byte leaf ({p.name})\n"
  IO.println ("| Depth | proof bytes | compressions | worth, WU | merkle root, us | " ++
    "taproot, us | merkle root block, s | taproot block, s |")
  IO.println "|---:|---:|---:|---:|---:|---:|---:|---:|"
  for d in [0, 1, 2, 8, 20, 128] do
    let n := openCompressions 51 d
    let weight := inputBase + 1 + 52 + Shape.itemSize (1 + 32 * d)
    let t : Rat := n * p.sha256
    let tr : Rat := (n + sha256Blocks 64) * p.sha256 + p.tweak
    IO.println (s!"| {d} | {1 + 32 * d} | {n} | {workCharge n} | {show2 (t / 1_000_000)} | " ++
      s!"{show2 (tr / 1_000_000)} | {show2 (seconds (t / weight))} | " ++
      s!"{show2 (seconds (tr / (weight + 32)))} |")

/-- Print every table. -/
def report : IO Unit := do
  for p in [m4, m4Portable, m4Target] do reportWorst p
  reportPrice
  for p in [m4, m4Portable] do reportOpen p
  reportShapes 300 m4Portable
  reportShapes 731 m4Portable

end Tests.ValidationCost
