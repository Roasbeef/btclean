import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockHashErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockLater
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockMap
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockRoot
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockSigOps
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockUnique
import BtcLean.Impl.ISA.RV64.Chain.SanityLibs

/-!
  # The body of a block in btcd's checkBlockSanity on RV64

  Behind the call of `Block.Transactions` the function looks at the coinbases,
  the transactions, the merkle root, the ids and the signature operations.

  Checked claims:
  * `leads_sanityBody`: this part accepts exactly the blocks that pass
    `BodyChecked`, if the length of the block is right.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {more : List (Word × Nat)}
  {e k : Nat} {r : Nat → Word} {m : Memory} {p : Word} {times : Nat → Prop} {b : BtcLean.Block}

/-- The heap has room for more than is needed. -/
theorem SanityState.less (h : SanityState G S c more k r m) (le : e ≤ k) :
    SanityState G S c more e r m :=
  { h with
    now := h.now.less (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩)
      (fun _ mem => nomatch mem) le_rfl le }

/-- This pays for the body of a block with these transactions. -/
def bodyCost (G : Program) (V : SetView) (txs : List Tx) : Nat :=
  eachCost G V txs + (calcCost G txs + (hashCost G txs + (countsCost G txs + 4 * G.fee) +
    V.total txs.length + G.fee))

/-- What the function does with the caches if it accepts, and its verdict. -/
def BodyVerdict (G : Program) (c : SanityCall) (accept : Prop) (q : Nat → Word) (heap : Memory) :
    Prop :=
  Verdict accept (q 10) ∧ (accept → ∃ new, NewCaches G c.A.mem c.hs c.bs c.txs new heap)

/-- An error is right if the block breaks a rule. -/
theorem bodyVerdict_error {accept : Prop} {s : Btcd.RiscV.State} (no : ¬accept)
    (h : Leads G.p G.lib s (Returned G ⟨btcdRV64BlockSanityBase, c.r, c.A.mem⟩ c.A.writes c.A.cost
      fun q _ => q 10 = ruleErrorTable)) :
    Leads G.p G.lib s (Returned G ⟨btcdRV64BlockSanityBase, c.r, c.A.mem⟩ c.A.writes c.A.cost
      (BodyVerdict G c accept)) :=
  h.mono fun _ back => back.imp fun _ _ value =>
    ⟨⟨fun yes => absurd yes no, fun _ => value⟩, fun yes => absurd yes no⟩

set_option maxRecDepth 65536 in
/-- The function checks the body of the block. -/
theorem leads_sanityBody (libs : SanityLibs G S V p times) (room : SanityRoom G c)
    (box : BlockBoxAt G S (c.r 10) b) (txs : c.txs = b.txs.val)
    (at_bs : ∀ i < c.txs.length,
      c.bs[i]? = some (S.data (S.data (c.r 10 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 32) (fits : b.LengthWithinLimits) {cap : Nat}
    (few : c.txs.length ≤ cap) (small : cap < 2 ^ 63)
    (st : SanityState G S c more (bodyCost G V c.txs) r m)
    (at10 : r 10 = S.data (c.r 10 + 72#64)) (at11 : r 11 = BitVec.ofNat 64 c.txs.length)
    (at12 : r 12 = BitVec.ofNat 64 cap) :
    Leads G.p G.lib ⟨0x2fa390#64, r, m⟩
      (Returned G ⟨btcdRV64BlockSanityBase, c.r, c.A.mem⟩ c.A.writes c.A.cost
        (BodyVerdict G c (BodyChecked b))) := by
  obtain ⟨rt, lib, sets, msg, token, -, -, -, gl, types, types', -, -, lengths, opcodes⟩ := libs
  have items := box.txs
  rw [← txs] at items
  obtain ⟨some, count, base⟩ := fits
  simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at count base
  rw [← txs] at some count
  obtain ⟨tx, rest, shape⟩ := List.exists_cons_of_ne_nil some
  have length : c.txs.length = rest.length + 1 := by rw [shape, List.length_cons]
  have short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32 :=
    fun tx mem => by
      have := tx_size_le (b := b) (tx := tx) (txs ▸ mem)
      omega
  have scripts : ∀ tx ∈ c.txs, ShortScripts tx ∧ tx.strippedSize < 2 ^ 32 := fun tx mem => by
    have lt := (short tx mem).1
    have := script_size_le tx
    exact ⟨⟨fun i one => (this.1 i one).trans_lt lt, fun o one => (this.2 o one).trans_lt lt⟩,
      by omega⟩
  have paid : 4 * G.fee ≤ bodyCost G V c.txs := by rw [bodyCost]; omega
  refine leads_sanityFirst lib gl room shape items few small st at10 at11 at12
    (fun coinbase q heap st slots saved at10 at11 at6 at5 at7 => ?_) fun no q heap st => ?_
  swap
  · refine bodyVerdict_error (fun all => no ?_) (blockError_first rt gl room (st.less paid))
    have := all.first
    rwa [Block.FirstIsCoinbase, ← txs, shape] at this
  have rows := items
  rw [shape] at rows
  obtain ⟨-, -, -, tail⟩ := rows
  refine leads_sanityLater lib gl room (n := rest.length) (by omega) rest (i := 0) (by omega) st
    slots saved ?_ at6 at7 at10 at11 (fun no q heap st => ?_)
    fun later q heap st slots at10 at11 => ?_
  · cases rest with
    | nil => trivial
    | cons => rwa [at5 (by simp)]
  · refine bodyVerdict_error (fun all => no ?_) (blockError_later rt gl room (st.less paid))
    have := all.later
    rwa [Block.NoLaterCoinbase, ← txs, shape] at this
  obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
    self, msg_⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  go_run 856
  rw [bodyCost] at now
  refine leads_sanityEach rt lib gl sets room (by omega) c.txs (i := 0) (by omega)
    (by sanity_state) slots (by simpa only [↓readPut, at10] using items)
    (fun tx mem => by have := (short tx mem).1; omega) (by tx_fact) (by tx_fact)
    (fun no q heap st value => ?_) fun each q heap st slots => ?_
  · refine bodyVerdict_error (fun all => no (txs ▸ all.each)) ?_
    clear now boxes jumps code sizes merkle sigOps header work time still skirts
    obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
      self, msg_⟩ := st
    have still := now.world.still
    have skirts := now.skirts
    go_run
    exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
  clear now boxes jumps code sizes merkle sigOps header work time still skirts
  refine leads_sanityRoot rt lib msg types types' lengths room box txs at_bs (by omega) (by omega)
    short st slots (fun no more q heap st at_ => ?_) fun root more q heap st slots => ?_
  · refine bodyVerdict_error (fun all => no (txs ▸ all.root)) (blockError_root rt gl types room
      (st.less (by omega)) ?_ ?_ at_)
    · exact box.msg.own.part (by region)
    · have shown := box.msg.shown
      region
  refine leads_sanityMap lib gl sets room st slots fun q heap st slots at5 at6 at7 map => ?_
  refine leads_sanityUnique (N := c.txs.length) (i := 0) (ms := []) (taken := 0)
    (e := countsCost G c.txs + 4 * G.fee) rt sets msg types types' room items at_bs (by omega)
    le_rfl (fun tx mem => (short tx mem).1) (by omega) (st.less (by simp)) slots
    Pool.nil (fun _ mem => nomatch mem) (by simpa using map)
    (by simpa using at5) at6 at7 (by simp) (fun no more h q heap st own shown far at_ => ?_)
    fun unique more q heap st slots at6 at8 => ?_
  · exact bodyVerdict_error (fun all => no (txs ▸ all.unique)) (blockError_double rt gl room
      (st.less (by omega)) own shown far at_)
  obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
    self, msg_⟩ := st
  have still := now.world.still
  have skirts := now.skirts
  go_run 1450
  refine leads_sanitySigOps rt token opcodes room (by omega) c.txs (i := 0) (done := 0) (by omega)
    (by sanity_state) ?_ (by simpa only [↓readPut, at6] using items) scripts (by tx_fact)
    (by tx_fact) (by tx_fact) (by decide) (fun no q heap st => ?_) fun sigs q heap st => ?_
  · exact slots.2
  · refine bodyVerdict_error (fun all => ?_) (blockError_sigOps rt gl room st)
    have := all.sigOps
    rw [Consensus.LegacySigOpCountWithinLimit, ← txs] at this
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockSigOpsCost] at this
    omega
  have body : BodyChecked b := by
    refine ⟨⟨txs ▸ some, ?_, ?_⟩, ?_, ?_, fun tx mem => each tx (txs ▸ mem),
      txs ▸ root, txs ▸ unique, ?_⟩
    · simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight, ← txs]
      omega
    · simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight]
      omega
    · rwa [Block.FirstIsCoinbase, ← txs, shape]
    · rwa [Block.NoLaterCoinbase, ← txs, shape]
    · rw [Consensus.LegacySigOpCountWithinLimit, ← txs]
      simp only [Consensus.witnessScaleFactor, Consensus.maxBlockSigOpsCost]
      omega
  clear now boxes jumps code sizes merkle sigOps header work time still skirts
  obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
    self, msg_⟩ := st
  have still := now.world.still
  have skirts := now.skirts
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact)
    ⟨.yes body (by tx_fact), fun _ => ⟨_, boxes.fresh, boxes.caches⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
