import Shrincs.Hasher

/-!
  # Four SHA-256 lanes and the chain scheduler (btcd PR 44)

  btcd's `shrincs` branch (Roasbeef/btcd PR 44, merged at 4f113e9) hashes
  four WOTS chains at once. Every F, H or PRF input after the `pk_seed` block
  is a single 64-byte block, and the blocks of one one-time key share their
  first 16 bytes. `lanes.go` keeps that shared head once and a 48-byte tail
  per lane. `compress4` runs the four compressions with the CPU's SHA-256
  instructions and keeps the first 16 bytes of each result: on arm64 with
  SHA256H/H2/SU0/SU1 (`lanes_arm64.s`), on amd64 with SHA-NI
  SHA256RNDS2/MSG1/MSG2, two lanes at a time (`lanes_amd64.s`). Under
  `-tags purego` neither kernel is built and `compress` falls back to one
  `finish`-style compression per lane. `(*hasher).chains` schedules the
  chains on the four lanes: it starts them longest first, advances every
  running lane by one step per call to `compress`, and gives a lane whose
  chain finished the next chain that has not started.

  This module does not reason about the Go code. It states the hypothesis
  both assembly kernels have to discharge, composes it with the spec, and
  proves the scheduling argument against a model of `chains`.

  `Compress4Contract` is the hypothesis on `compress4`. Given chaining words
  `cv`, a 16-byte head and four 48-byte tails, it returns, for each tail, the
  first 16 bytes of the digest bytes of one SHA-256 compression of
  `head ++ tail` from `cv`. Nothing in it mentions SHRINCS or an
  architecture; it is a statement about four independent compressions that
  share their first 16 block bytes, which is what an ISA-level proof of
  either kernel would establish. That proof also owes three facts the pure
  function cannot state: the kernel writes only the `out` array, so the
  head, the tails and the state survive for the next round; it reads the
  state as eight native-endian words a to h and finds the head at offset
  0, tail `i` at `16 + 48 i` and output `i` at `208 + 16 i` of `lanes`; and
  the state it is passed, `t.chaining`, holds the `pk_seed` chaining words,
  `seedState pkSeed` here, which `newHasher` reads out of the saved state.

  `compress4_hashF` composes the contract with the spec: with the first 16
  bytes of a chain's address as the head and `lanes.set`'s tails, the four
  outputs are the spec's `hashF` of the four lanes' addresses and nodes. It
  rests on `laneOut_seedState`, one lane from the `pk_seed` chaining words is
  `hashF`, and `laneTail_pack`, the head and a tail are the address and node
  `hashF` hashes. `laneTail_pack` holds for any address type and first word,
  so it covers the WOTS-TW and WOTS+C chain steps and the PRF lanes
  `chainSecrets` runs.

  The scheduler model keeps the not-yet-started chains in a list `todo` and
  the running lanes in a list. A round advances every running lane by one
  step and then settles the lanes in order: a lane that has not reached its
  stop stays; a finished lane writes its value back to its chain and, if
  `todo` is not empty, is replaced by the next chain. Go moves the last
  lane into a finished lane's slot when nothing is left to start; the model
  drops the lane in place. The order of the lanes decides only which slot a
  chain runs in, never what it computes, and the theorem below holds for
  every order of `todo`, so the longest-first sort affects speed and not the
  result. The model has no slots; `Chains.lean` proves Go's swap-remove,
  which copies a moved lane's tail and output, against the Go code.

  Checked claims:
  - `laneOut_seedState`: one lane compression from the `pk_seed` state is
    `hashF`.
  - `laneTail_pack`: the first 16 bytes of `pack h i ty w1 0 0` and a lane's
    tail form the address `pack h i ty w1 c j` and the node, for `c < 2^16`;
    `laneTail_head` is its WOTS-TW case.
  - `laneTail_length`: a lane tail is 48 bytes.
  - `compress4_hashF`: under `Compress4Contract`, the four lanes of
    `compress4` are four `hashF` calls at the lanes' addresses.
  - `steps_succ`, `steps_eq_chainSteps`: one more chain step applies the step
    function at `start + n`, and on byte lists `steps` is the spec's
    `chainSteps`.
  - `schedule_eq_serial`: with at least one lane, enough rounds, and a `todo`
    list of distinct chains of positive length, the scheduler leaves every
    chain in `todo` at its serial result and every other chain unchanged.
-/

namespace Perennial
namespace ShrincsLanes

open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256 (St compress compressAll init digestBytes)

/-! ## The `compress4` hypothesis -/

/-- The first 16 bytes of the digest bytes of one SHA-256 compression of the
block `head ++ tail` from the chaining words `cv`. This is what a lane
outputs. -/
def laneOut (cv : St) (head tail : List w8) : List w8 :=
  (digestBytes (compress cv (head ++ tail))).take 16

/-- **The contract `compress4` has to meet**, on arm64 and amd64 alike. For any
chaining words `cv`, a 16-byte head and four 48-byte tails,
`compress4 cv head tails` is, lane by lane, the first 16 bytes of one SHA-256
compression of `head ++ tail` from `cv`. The frame, layout and state
obligations in the module header are what an ISA-level proof adds. -/
def Compress4Contract (compress4 : St → List w8 → List (List w8) → List (List w8)) : Prop :=
  ∀ (cv : St) (head : List w8) (tails : List (List w8)),
    head.length = 16 → tails.length = 4 → (∀ t ∈ tails, t.length = 48) →
      compress4 cv head tails = tails.map (laneOut cv head)

/-! ## One lane is `hashF` -/

/-- The chaining words after the block `pk_seed ‖ 0^48`. -/
def seedState (pkSeed : List UInt8) : St :=
  compressAll init (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48))

/-- From the `pk_seed` chaining words, the lane compression of the 38-byte
message `adr.toBytes ++ x`, padded as the second block of a 102-byte message,
is `hashF pkSeed adr x`. -/
theorem laneOut_seedState (pkSeed : List UInt8) (adr : BtcLean.Shrincs.Address)
    (x : List UInt8) (hpk : pkSeed.length = 16) (hx : x.length = 16) :
    laneOut (seedState pkSeed) [] (ofU8 (adr.toBytes ++ x) ++ ShrincsGo.padTail 38) =
      ofU8 (BtcLean.Shrincs.hashF pkSeed adr x) := by
  have hpre : (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)).length = 64 :=
    ShrincsGo.seedBlock_length pkSeed hpk
  have hm : (ofU8 (adr.toBytes ++ x)).length = 38 := by
    simp [ofU8, BtcLean.Shrincs.Address.toBytes_length, hx]
  have hblk : (ofU8 (adr.toBytes ++ x) ++ ShrincsGo.padTail 38).length = 64 := by
    rw [List.length_append, hm, ShrincsGo.padTail_length]; rfl
  have hcb := TxscriptHash.S256.compressAll_cons_block (seedState pkSeed)
    (ofU8 (adr.toBytes ++ x) ++ ShrincsGo.padTail 38) [] hblk
  rw [List.append_nil, TxscriptHash.S256.compressAll_short _ [] (by simp)] at hcb
  have hall : compressAll init (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++
      (ofU8 (adr.toBytes ++ x) ++ ShrincsGo.padTail 38)) =
      compress (seedState pkSeed) (ofU8 (adr.toBytes ++ x) ++ ShrincsGo.padTail 38) := by
    rw [TxscriptHash.S256.compressAll_append _ _ _ (by rw [hpre]), ← hcb]
    rfl
  have hd := ShrincsGo.digest_padded (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48))
    (ofU8 (adr.toBytes ++ x)) hpre (by omega)
  rw [hm, List.append_assoc, hall] at hd
  simp only [laneOut, List.nil_append, hd]
  rw [show ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ ofU8 (adr.toBytes ++ x) =
      ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ x) by
    simp only [ofU8, ← List.map_append, List.append_assoc], ShrincsGo.sha256_go]
  simp only [BtcLean.Shrincs.hashF, ofU8, List.map_take]

/-- The 48-byte tail `lanes.set` writes for chain `c` at step `j` with chain
value `x`: the low half of the chain word, the step word, the node, `0x80`,
zeros, and the bit length of a 102-byte message. -/
def laneTail (c j : Nat) (x : List UInt8) : List w8 :=
  ofU8 (BtcLean.Shrincs.toBytesBE 2 c ++ BtcLean.Shrincs.toBytesBE 4 j ++ x) ++
    ShrincsGo.padTail 38

/-- For a chain index `c < 2^16`, the first 16 bytes of the address
`pack h i ty w1 0 0` followed by `laneTail c j x` is the address
`pack h i ty w1 c j`, then `x`, then the padding of a 38-byte message. The head
is shared by every lane because only the low half of the second word differs
between chains. -/
theorem laneTail_pack (h i ty w1 c j : Nat) (x : List UInt8) (hc : c < 2 ^ 16) :
    ofU8 ((BtcLean.Shrincs.Address.pack h i ty w1 0 0).take 16) ++ laneTail c j x =
      ofU8 (BtcLean.Shrincs.Address.pack h i ty w1 c j ++ x) ++ ShrincsGo.padTail 38 := by
  have hc4 : BtcLean.Shrincs.toBytesBE 4 c =
      BtcLean.Shrincs.toBytesBE 2 0 ++ BtcLean.Shrincs.toBytesBE 2 c := by
    simp only [BtcLean.Shrincs.toBytesBE]
    rw [show c / 256 / 256 = 0 by omega]
    rfl
  have h0 : BtcLean.Shrincs.toBytesBE 4 0 =
      BtcLean.Shrincs.toBytesBE 2 0 ++ BtcLean.Shrincs.toBytesBE 2 0 := by decide
  have key : (BtcLean.Shrincs.Address.pack h i ty w1 0 0).take 16 ++
      (BtcLean.Shrincs.toBytesBE 2 c ++ BtcLean.Shrincs.toBytesBE 4 j ++ x) =
      BtcLean.Shrincs.Address.pack h i ty w1 c j ++ x := by
    have e : BtcLean.Shrincs.Address.pack h i ty w1 0 0 =
        (BtcLean.Shrincs.toBytesBE 1 h ++ BtcLean.Shrincs.toBytesBE 8 i ++
          BtcLean.Shrincs.toBytesBE 1 ty ++
          BtcLean.Shrincs.toBytesBE 4 w1 ++ BtcLean.Shrincs.toBytesBE 2 0) ++
        (BtcLean.Shrincs.toBytesBE 2 0 ++ BtcLean.Shrincs.toBytesBE 4 0) := by
      simp only [BtcLean.Shrincs.Address.pack, h0, List.append_assoc]
    rw [e, List.take_left' (by simp)]
    simp only [BtcLean.Shrincs.Address.pack, hc4, List.append_assoc]
  simp only [laneTail]
  rw [← List.append_assoc, show ∀ A B : List UInt8, ofU8 A ++ ofU8 B = ofU8 (A ++ B) from
    fun A B => (List.map_append ..).symm, key]

/-- The WOTS-TW case of `laneTail_pack`: the head of chain 0 at step 0 and the
tail for chain `c` at step `j` form the address of chain `c` at step `j`. -/
theorem laneTail_head (h i kp c j : Nat) (x : List UInt8) (hc : c < 2 ^ 16) :
    ofU8 ((BtcLean.Shrincs.Address.wotsTwHash h i kp 0 0).toBytes.take 16) ++ laneTail c j x =
      ofU8 ((BtcLean.Shrincs.Address.wotsTwHash h i kp c j).toBytes ++ x) ++
        ShrincsGo.padTail 38 :=
  laneTail_pack h i _ kp c j x hc

/-- A lane tail is 48 bytes. -/
theorem laneTail_length (c j : Nat) (x : List UInt8) (hx : x.length = 16) :
    (laneTail c j x).length = 48 := by
  simp [laneTail, ofU8, ShrincsGo.padTail_length, hx, ShrincsGo.paddedLen]

/-- **Four lanes are four `hashF` calls.** Under `Compress4Contract`, from the
`pk_seed` chaining words, with the first 16 bytes of `pack h i ty w1 0 0` as
the head and, for each of four lanes `(c, j, x)` with `c < 2^16` and a 16-byte
`x`, the tail `laneTail c j x`, `compress4` returns, lane by lane,
`hashF pkSeed (adr c j) x` for any address family `adr` whose address for
`(c, j)` serializes as `pack h i ty w1 c j`. The WOTS-TW and WOTS+C chain
steps (`wotsTwHash h i kp`, `wotsCHash h i`) are such families, and so are
the PRF lanes at step 0, since `prf pkSeed sk adr` is `hashF pkSeed adr sk`. -/
theorem compress4_hashF (compress4 : St → List w8 → List (List w8) → List (List w8))
    (H : Compress4Contract compress4) (pkSeed : List UInt8) (hpk : pkSeed.length = 16)
    (h i ty w1 : Nat) (adr : Nat → Nat → BtcLean.Shrincs.Address)
    (hadr : ∀ c j, (adr c j).toBytes = BtcLean.Shrincs.Address.pack h i ty w1 c j)
    (lanes : List (Nat × Nat × List UInt8)) (hl : lanes.length = 4)
    (hok : ∀ l ∈ lanes, l.1 < 2 ^ 16 ∧ l.2.2.length = 16) :
    compress4 (seedState pkSeed) (ofU8 ((BtcLean.Shrincs.Address.pack h i ty w1 0 0).take 16))
        (lanes.map fun l => laneTail l.1 l.2.1 l.2.2) =
      lanes.map fun l => ofU8 (BtcLean.Shrincs.hashF pkSeed (adr l.1 l.2.1) l.2.2) := by
  rw [H _ _ _ (by simp [ofU8, BtcLean.Shrincs.Address.pack_length]) (by simp [hl])
    (by
      intro t ht
      obtain ⟨l, hl', rfl⟩ := List.mem_map.mp ht
      exact laneTail_length _ _ _ (hok l hl').2), List.map_map]
  apply List.map_congr_left
  intro l hl'
  obtain ⟨hc, hx⟩ := hok l hl'
  have e : laneOut (seedState pkSeed)
      (ofU8 ((BtcLean.Shrincs.Address.pack h i ty w1 0 0).take 16)) (laneTail l.1 l.2.1 l.2.2) =
      laneOut (seedState pkSeed) []
        (ofU8 ((adr l.1 l.2.1).toBytes ++ l.2.2) ++ ShrincsGo.padTail 38) := by
    rw [hadr, ← laneTail_pack h i ty w1 l.1 l.2.1 l.2.2 hc]
    simp only [laneOut, List.nil_append]
  simp only [Function.comp, e]
  exact laneOut_seedState pkSeed _ _ hpk hx

/-! ## The scheduler -/

section Scheduler

variable {α : Type}

/-- `n` chain steps from `v`, the first at index `s`: the generic form of the
spec's `chainSteps`. -/
def steps (f : Nat → α → α) : α → Nat → Nat → α
  | v, _, 0 => v
  | v, s, n + 1 => steps f (f s v) (s + 1) n

/-- Running `n + 1` chain steps is running `n` steps and then applying `f` at
`s + n`. -/
theorem steps_succ (f : Nat → α → α) (v : α) (s n : Nat) :
    steps f v s (n + 1) = f (s + n) (steps f v s n) := by
  induction n generalizing v s with
  | zero => rfl
  | succ n ih =>
    rw [steps, ih, steps]
    congr 1
    omega

/-- On byte lists, `steps` is the spec's `chainSteps`. -/
theorem steps_eq_chainSteps (f : Nat → List UInt8 → List UInt8) (v : List UInt8) (s n : Nat) :
    steps f v s n = BtcLean.Shrincs.chainSteps f v s n := by
  induction n generalizing v s with
  | zero => rfl
  | succ n ih => exact ih (f s v) (s + 1)

/-- A running lane: the chain it advances, its current step, the step at
which it stops, and the chain value at the current step. -/
structure Lane (α : Type) where
  /-- The chain index. -/
  chain : Nat
  /-- The next step to compute. -/
  step : Nat
  /-- The step at which the chain is done. -/
  stop : Nat
  /-- The chain value before `step`. -/
  value : α

/-- The lane that starts chain `c`, from `lo c` to `hi c`, with its current
value. -/
def Lane.start (lo hi : Nat → Nat) (x : Nat → α) (c : Nat) : Lane α :=
  ⟨c, lo c, hi c, x c⟩

/-- One step of a lane: `F c j` applied to the value, and the step advanced.
In Go this is one call to `compress` followed by `r.step++`. -/
def Lane.advance (F : Nat → Nat → α → α) (l : Lane α) : Lane α :=
  ⟨l.chain, l.step + 1, l.stop, F l.chain l.step l.value⟩

/-- The scheduler's state: chains not yet started, running lanes, and the
chain values. -/
abbrev SchedState (α : Type) := List Nat × List (Lane α) × (Nat → α)

/-- Settle one advanced lane, as the body of Go's inner loop does: keep it if
it has not reached its stop; otherwise write its value back and start the
next chain in its place, or drop it when nothing is left to start. -/
def settle (lo hi : Nat → Nat) (s : SchedState α) (l : Lane α) : SchedState α :=
  if l.step < l.stop then (s.1, s.2.1 ++ [l], s.2.2)
  else
    let x := Function.update s.2.2 l.chain l.value
    match s.1 with
    | c :: todo => (todo, s.2.1 ++ [Lane.start lo hi x c], x)
    | [] => ([], s.2.1, x)

/-- One round: advance every running lane, then settle them in order. -/
def round (F : Nat → Nat → α → α) (lo hi : Nat → Nat) (s : SchedState α) : SchedState α :=
  (s.2.1.map (Lane.advance F)).foldl (settle lo hi) (s.1, [], s.2.2)

/-- Rounds until no lane runs, for at most `fuel` rounds. -/
def run (F : Nat → Nat → α → α) (lo hi : Nat → Nat) : Nat → SchedState α → (Nat → α)
  | 0, s => s.2.2
  | fuel + 1, s => if s.2.1 = [] then s.2.2 else run F lo hi fuel (round F lo hi s)

/-- The scheduler with `k` lanes: start the first `k` chains of `todo`, then
run. -/
def schedule (k : Nat) (F : Nat → Nat → α → α) (lo hi : Nat → Nat) (todo : List Nat)
    (x : Nat → α) (fuel : Nat) : Nat → α :=
  run F lo hi fuel (todo.drop k, (todo.take k).map (Lane.start lo hi x), x)

/-- The remaining work of a state: the steps of every chain not yet started
and of every running lane. -/
def work (lo hi : Nat → Nat) (s : SchedState α) : Nat :=
  (s.1.map (fun c => hi c - lo c)).sum + (s.2.1.map (fun l => l.stop - l.step)).sum

/-- The scheduler's invariant between rounds, relative to the initial values
`x0` and the initial work list `T0`. -/
structure Inv (F : Nat → Nat → α → α) (lo hi : Nat → Nat) (x0 : Nat → α) (T0 : List Nat)
    (s : SchedState α) : Prop where
  /-- No chain is both waiting and running, or running twice. -/
  nodup : (s.1 ++ s.2.1.map Lane.chain).Nodup
  /-- A waiting chain is an initial chain and still has its initial value. -/
  todo : ∀ c ∈ s.1, c ∈ T0 ∧ s.2.2 c = x0 c
  /-- A running lane is partway along an initial chain, at its serial value. -/
  lane : ∀ l ∈ s.2.1, l.chain ∈ T0 ∧ l.stop = hi l.chain ∧ lo l.chain ≤ l.step ∧
    l.step < l.stop ∧ l.value = steps (F l.chain) (x0 l.chain) (lo l.chain) (l.step - lo l.chain)
  /-- Every other chain holds its final value: the serial result for an
  initial chain, the initial value otherwise. -/
  done : ∀ c, c ∉ s.1 → c ∉ s.2.1.map Lane.chain →
    s.2.2 c = if c ∈ T0 then steps (F c) (x0 c) (lo c) (hi c - lo c) else x0 c
  /-- Lanes run out only after every chain has started. -/
  drain : s.2.1 = [] → s.1 = []


/-- The invariant in the middle of a round, with the advanced lanes `P` still
to settle. -/
structure Mid (F : Nat → Nat → α → α) (lo hi : Nat → Nat) (x0 : Nat → α) (T0 : List Nat)
    (s : SchedState α) (P : List (Lane α)) : Prop where
  /-- No chain appears twice among the waiting, settled and pending lanes. -/
  nodup : (s.1 ++ s.2.1.map Lane.chain ++ P.map Lane.chain).Nodup
  /-- A waiting chain is an initial chain and still has its initial value. -/
  todo : ∀ c ∈ s.1, c ∈ T0 ∧ s.2.2 c = x0 c
  /-- A settled lane is partway along an initial chain. -/
  lane : ∀ l ∈ s.2.1, l.chain ∈ T0 ∧ l.stop = hi l.chain ∧ lo l.chain ≤ l.step ∧
    l.step < l.stop ∧ l.value = steps (F l.chain) (x0 l.chain) (lo l.chain) (l.step - lo l.chain)
  /-- A pending lane has advanced at most to its stop. -/
  pend : ∀ l ∈ P, l.chain ∈ T0 ∧ l.stop = hi l.chain ∧ lo l.chain ≤ l.step ∧
    l.step ≤ l.stop ∧ l.value = steps (F l.chain) (x0 l.chain) (lo l.chain) (l.step - lo l.chain)
  /-- Every other chain holds its final value. -/
  done : ∀ c, c ∉ s.1 → c ∉ s.2.1.map Lane.chain → c ∉ P.map Lane.chain →
    s.2.2 c = if c ∈ T0 then steps (F c) (x0 c) (lo c) (hi c - lo c) else x0 c

variable {F : Nat → Nat → α → α} {lo hi : Nat → Nat} {x0 : Nat → α} {T0 : List Nat}

/-- An element in the middle of a list without duplicates is in neither side,
and the two sides together have no duplicates. -/
theorem nodup_middle {A B : List Nat} {a : Nat} (h : (A ++ a :: B).Nodup) :
    a ∉ A ∧ a ∉ B ∧ (A ++ B).Nodup := by
  have h' := List.perm_middle.nodup_iff.1 h
  rw [List.nodup_cons, List.mem_append, not_or] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

/-- Settling one pending lane keeps the mid-round invariant. -/
theorem Mid.settle (hpos : ∀ c ∈ T0, lo c < hi c) {s : SchedState α} {l : Lane α}
    {P : List (Lane α)} (H : Mid F lo hi x0 T0 s (l :: P)) :
    Mid F lo hi x0 T0 (settle lo hi s l) P := by
  obtain ⟨todo, acc, x⟩ := s
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := H.pend l (by simp)
  have hO : (todo ++ acc.map Lane.chain ++ l.chain :: P.map Lane.chain).Nodup := by
    simpa using H.nodup
  obtain ⟨hlA, hlP, hAB⟩ := nodup_middle hO
  simp only [List.mem_append, not_or] at hlA
  by_cases hk : l.step < l.stop
  · simp only [ShrincsLanes.settle, hk, ↓reduceIte]
    refine ⟨by simpa [List.append_assoc] using H.nodup, H.todo, ?_,
      fun l' hl' => H.pend l' (by simp [hl']), ?_⟩
    · intro l' hl'
      simp only [List.mem_append, List.mem_singleton] at hl'
      rcases hl' with hl' | rfl
      · exact H.lane l' hl'
      · exact ⟨hl1, hl2, hl3, hk, hl5⟩
    · intro c h1 h2 h3
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton, not_or] at h2
      exact H.done c h1 h2.1 (by simp [h2.2, h3])
  · have hfin :
        l.value = steps (F l.chain) (x0 l.chain) (lo l.chain) (hi l.chain - lo l.chain) := by
      rw [hl5, show l.step = hi l.chain by omega]
    have hupd : ∀ c, c ≠ l.chain → Function.update x l.chain l.value c = x c := fun c hc =>
      Function.update_of_ne hc _ _
    cases todo with
    | nil =>
      simp only [ShrincsLanes.settle, hk, ↓reduceIte]
      refine ⟨by simpa using hAB, by simp, H.lane, fun l' hl' => H.pend l' (by simp [hl']), ?_⟩
      intro c _ h2 h3
      dsimp only
      by_cases hc : c = l.chain
      · subst hc
        simp only [Function.update_self, hfin, hl1, ↓reduceIte]
      · rw [hupd c hc]
        exact H.done c (by simp) h2 (by simp [hc, h3])
    | cons c0 todo =>
      simp only [ShrincsLanes.settle, hk, ↓reduceIte]
      have hc0 : c0 ≠ l.chain := fun h => hlA.1 (by simp [h])
      obtain ⟨hc0T, hc0x⟩ := H.todo c0 (by simp)
      have hc0x' : x c0 = x0 c0 := hc0x
      refine ⟨?_, ?_, ?_, fun l' hl' => H.pend l' (by simp [hl']), ?_⟩
      · have hp : (todo ++ (acc.map Lane.chain ++ [c0]) ++ P.map Lane.chain).Perm
            (c0 :: (todo ++ acc.map Lane.chain ++ P.map Lane.chain)) := by
          simpa [List.append_assoc] using
            (List.perm_middle (l₁ := todo ++ acc.map Lane.chain) (a := c0)
              (l₂ := P.map Lane.chain))
        simp only [List.map_append, List.map_cons, List.map_nil, Lane.start]
        refine hp.nodup_iff.2 ?_
        have hAB' : (c0 :: todo ++ acc.map Lane.chain ++ P.map Lane.chain).Nodup := hAB
        simpa [List.append_assoc] using hAB'
      · intro c hc
        have hcl : c ≠ l.chain := fun h => hlA.1 (by rw [← h]; simp [hc])
        obtain ⟨h1, h2⟩ := H.todo c (by simp [hc])
        have h2' : x c = x0 c := h2
        exact ⟨h1, by dsimp only; rw [hupd c hcl, h2']⟩
      · intro l' hl'
        simp only [List.mem_append, List.mem_singleton] at hl'
        rcases hl' with hl' | rfl
        · exact H.lane l' hl'
        · refine ⟨hc0T, rfl, le_rfl, hpos c0 hc0T, ?_⟩
          change Function.update x l.chain l.value c0 = steps (F c0) (x0 c0) (lo c0) (lo c0 - lo c0)
          rw [hupd c0 hc0, hc0x', Nat.sub_self]
          rfl
      · intro c h1 h2 h3
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton, not_or, Lane.start] at h2
        dsimp only
        by_cases hc : c = l.chain
        · subst hc
          simp only [Function.update_self, hfin, hl1, ↓reduceIte]
        · rw [hupd c hc]
          exact H.done c (by simp [h1, h2.2]) h2.1 (by simp [hc, h3])

/-- Settling all the pending lanes in order keeps the mid-round invariant. -/
theorem Mid.foldl (hpos : ∀ c ∈ T0, lo c < hi c) :
    ∀ {s : SchedState α} {P : List (Lane α)}, Mid F lo hi x0 T0 s P →
      Mid F lo hi x0 T0 (P.foldl (ShrincsLanes.settle lo hi) s) []
  | _, [], H => H
  | _, _ :: _, H => by rw [List.foldl_cons]; exact Mid.foldl hpos (H.settle hpos)

/-- If a fold of `settle` over a non-empty list leaves no lane, then no chain is
left to start. -/
theorem foldl_settle_drain (lo hi : Nat → Nat) :
    ∀ (P : List (Lane α)) (s : SchedState α), (P.foldl (settle lo hi) s).2.1 = [] →
      (P = [] ∧ s.2.1 = []) ∨ (P.foldl (settle lo hi) s).1 = []
  | [], _, h => Or.inl ⟨rfl, h⟩
  | l :: P, s, h => by
    rcases foldl_settle_drain lo hi P (settle lo hi s l) h with ⟨rfl, h'⟩ | h'
    · right
      obtain ⟨todo, acc, x⟩ := s
      change (settle lo hi (todo, acc, x) l).1 = []
      unfold ShrincsLanes.settle at h' ⊢
      by_cases hk : l.step < l.stop
      · simp [hk] at h'
      · cases todo with
        | nil => simp [hk]
        | cons c0 todo => simp [hk] at h'
    · exact Or.inr h'

/-- The work of a state with pending lanes: the waiting chains, the settled
lanes and the pending lanes. -/
def midWork (lo hi : Nat → Nat) (s : SchedState α) (P : List (Lane α)) : Nat :=
  (s.1.map (fun c => hi c - lo c)).sum + (s.2.1.map (fun l => l.stop - l.step)).sum +
    (P.map (fun l => l.stop - l.step)).sum

/-- Settling a lane moves its work between the lists and loses none. -/
theorem midWork_settle (s : SchedState α) (l : Lane α) (P : List (Lane α)) :
    midWork lo hi (settle lo hi s l) P = midWork lo hi s (l :: P) := by
  obtain ⟨todo, acc, x⟩ := s
  unfold ShrincsLanes.settle midWork
  by_cases hk : l.step < l.stop
  · simp only [hk, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil]
    omega
  · cases todo with
    | nil =>
      simp only [hk, ↓reduceIte, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
      omega
    | cons c0 todo =>
      simp only [hk, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Lane.start]
      omega

/-- Settling all the pending lanes loses no work. -/
theorem midWork_foldl :
    ∀ (s : SchedState α) (P : List (Lane α)),
      midWork lo hi (P.foldl (settle lo hi) s) [] = midWork lo hi s P
  | _, [] => rfl
  | s, l :: P => by
    rw [List.foldl_cons, midWork_foldl, midWork_settle]

/-- Advancing lanes that have not reached their stops removes one step of work
per lane. -/
theorem work_advance (F : Nat → Nat → α → α) :
    ∀ (L : List (Lane α)), (∀ l ∈ L, l.step < l.stop) →
      ((L.map (Lane.advance F)).map (fun l => l.stop - l.step)).sum + L.length =
        (L.map (fun l => l.stop - l.step)).sum
  | [], _ => rfl
  | l :: L, h => by
    have h1 := h l (by simp)
    have h2 := work_advance F L (fun l' hl' => h l' (by simp [hl']))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Lane.advance]
    omega

/-- A round on a state with running lanes keeps the invariant and removes one
step of work per running lane. -/
theorem Inv.round (hpos : ∀ c ∈ T0, lo c < hi c) {s : SchedState α}
    (H : Inv F lo hi x0 T0 s) (hne : s.2.1 ≠ []) :
    Inv F lo hi x0 T0 (ShrincsLanes.round F lo hi s) ∧
      work lo hi (ShrincsLanes.round F lo hi s) + s.2.1.length = work lo hi s := by
  obtain ⟨todo, running, x⟩ := s
  have hM : Mid F lo hi x0 T0 (todo, [], x) (running.map (Lane.advance F)) := by
    refine ⟨?_, H.todo, by simp, ?_, ?_⟩
    · have : (running.map (Lane.advance F)).map Lane.chain = running.map Lane.chain := by
        simp only [List.map_map]; rfl
      simpa [this] using H.nodup
    · intro l' hl'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
      obtain ⟨h1, h2, h3, h4, h5⟩ := H.lane l hl
      refine ⟨h1, h2, by simp only [Lane.advance]; omega, by simp only [Lane.advance]; omega, ?_⟩
      simp only [Lane.advance]
      rw [show l.step + 1 - lo l.chain = (l.step - lo l.chain) + 1 by omega, steps_succ, h5,
        show lo l.chain + (l.step - lo l.chain) = l.step by omega]
    · intro c h1 _ h3
      have : (running.map (Lane.advance F)).map Lane.chain = running.map Lane.chain := by
        simp only [List.map_map]; rfl
      exact H.done c h1 (by simpa [this] using h3)
  have hF := Mid.foldl hpos hM
  unfold ShrincsLanes.round
  refine ⟨⟨by simpa using hF.nodup, hF.todo, hF.lane, fun c h1 h2 => hF.done c h1 h2 (by simp),
    fun h => ?_⟩, ?_⟩
  · rcases foldl_settle_drain lo hi _ _ h with ⟨h', _⟩ | h'
    · exact absurd (List.map_eq_nil_iff.1 h') hne
    · exact h'
  · have hw := midWork_foldl (lo := lo) (hi := hi) (todo, [], x) (running.map (Lane.advance F))
    have ha := work_advance F running (fun l hl => (H.lane l hl).2.2.2.1)
    simp only [midWork, List.map_nil, List.sum_nil, Nat.add_zero] at hw
    simp only [work] at hw ⊢
    omega

/-- Running from a state that satisfies the invariant, with at least as much
fuel as work, leaves every initial chain at its serial result and every
other chain unchanged. -/
theorem Inv.run (hpos : ∀ c ∈ T0, lo c < hi c) :
    ∀ (fuel : Nat) (s : SchedState α), Inv F lo hi x0 T0 s → work lo hi s ≤ fuel →
      ∀ c, ShrincsLanes.run F lo hi fuel s c =
        if c ∈ T0 then steps (F c) (x0 c) (lo c) (hi c - lo c) else x0 c
  | fuel, s, H, hw, c => by
    by_cases hr : s.2.1 = []
    · have ht := H.drain hr
      have hd := H.done c (by simp [ht]) (by simp [hr])
      cases fuel with
      | zero => exact hd
      | succ fuel => simp only [ShrincsLanes.run, hr, ↓reduceIte]; exact hd
    · obtain ⟨H', hw'⟩ := H.round hpos hr
      have hlen : 1 ≤ s.2.1.length := by
        cases h : s.2.1 with
        | nil => exact absurd h hr
        | cons _ _ => simp
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [ShrincsLanes.run, hr, ↓reduceIte]
        exact Inv.run hpos fuel _ H' (by omega) c
  termination_by fuel => fuel

/-- **The lane scheduler computes the serial chains.** With at least one
lane, a list `todo` of distinct chains each with `lo c < hi c`, and at least
as many rounds as chain steps in all, the scheduler leaves every chain in
`todo` at `steps (F c) (x0 c) (lo c) (hi c - lo c)`, its value after running
its steps one after another, and every other chain at its initial value. The
order of `todo` and the number of lanes do not matter. -/
theorem schedule_eq_serial (k : Nat) (hk : 1 ≤ k) (F : Nat → Nat → α → α)
    (lo hi : Nat → Nat) (todo : List Nat) (x0 : Nat → α) (fuel : Nat) (hnd : todo.Nodup)
    (hpos : ∀ c ∈ todo, lo c < hi c) (hfuel : (todo.map (fun c => hi c - lo c)).sum ≤ fuel)
    (c : Nat) :
    schedule k F lo hi todo x0 fuel c =
      if c ∈ todo then steps (F c) (x0 c) (lo c) (hi c - lo c) else x0 c := by
  have hchain : ((todo.take k).map (Lane.start lo hi x0)).map Lane.chain = todo.take k := by
    simp only [List.map_map]
    exact List.map_id' _
  have hperm : (todo.drop k ++ todo.take k).Perm todo := by
    have := List.perm_append_comm (l₁ := todo.take k) (l₂ := todo.drop k)
    rw [List.take_append_drop] at this
    exact this.symm
  have H : Inv F lo hi x0 todo (todo.drop k, (todo.take k).map (Lane.start lo hi x0), x0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [hchain]; exact hperm.nodup_iff.2 hnd
    · intro c hc; exact ⟨List.mem_of_mem_drop hc, rfl⟩
    · intro l hl
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
      have hct := List.mem_of_mem_take hc
      exact ⟨hct, rfl, le_rfl, hpos c hct, by simp [Lane.start, steps]⟩
    · intro c h1 h2
      simp only [hchain] at h2
      have : c ∉ todo := fun h => by
        rw [← List.take_append_drop k todo, List.mem_append] at h
        rcases h with h | h
        · exact h2 h
        · exact h1 h
      simp [this]
    · intro h
      simp only [List.map_eq_nil_iff, List.take_eq_nil_iff] at h
      rcases h with h | h
      · omega
      · simp [h]
  have hw : work lo hi (todo.drop k, (todo.take k).map (Lane.start lo hi x0), x0) =
      (todo.map (fun c => hi c - lo c)).sum := by
    simp only [work, List.map_map]
    have : ((fun l : Lane α => l.stop - l.step) ∘ Lane.start lo hi x0) = fun c => hi c - lo c := by
      funext c; rfl
    rw [this, ← List.sum_append, ← List.map_append]
    exact (hperm.map _).sum_eq
  exact Inv.run hpos fuel _ H (by omega) c

end Scheduler

end ShrincsLanes
end Perennial
