import BtcLean.Impl.ISA.X86.Chain.BtcdBlockEach
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockHashErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockLater
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockRoot
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockSigOps
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockUnique
import BtcLean.Impl.ISA.X86.Chain.Go.Weaken
import BtcLean.Impl.ISA.X86.Chain.SanityLibs

/-!
  # The body of a block in btcd's checkBlockSanity on x86-64

  Behind the call of `Block.Transactions` the function looks at the coinbases,
  the transactions, the merkle root, the ids and the signature operations.

  Checked claims:
  * `leads_sanityBody`: this part accepts exactly the blocks that pass
    `BodyChecked`, if the length of the block is right.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given SetView NewCaches Pool)
open BtcLean.Impl.ISA.RV64.Chain (ShortScripts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {more : List (Word × Nat)}
  {e k : Nat} {r : Nat → Word} {m : Memory} {p fs : Word} {times : Nat → Prop}
  {b : BtcLean.Block} {f g : Flags}

/-- This pays for the body of a block with these transactions. -/
def bodyCost (G : Program) (V : SetView) (txs : List Tx) : Nat :=
  eachCost G V txs + (calcCost G txs + (hashCost G txs + (countsCost G txs + 4 * G.fee) +
    V.total txs.length + G.fee))

/-- What the function does with the caches if it accepts, and its verdict. -/
def BodyVerdict (G : Program) (c : SanityCall) (accept : Prop) (q : Nat → Word) (heap : Memory) :
    Prop :=
  Verdict accept (q 0) ∧ (accept → ∃ new, NewCaches G.base c.start c.hs c.bs c.txs new heap)

/-- An error is right if the block breaks a rule. -/
theorem bodyVerdict_error {accept : Prop} {s : State} (no : ¬accept)
    (h : Leads G.p G.lib s (Returned G ⟨btcdAMD64BlockSanityBase, c.u, f, c.start, fs⟩ c.writes
      c.cost fun q _ => q 0 = ruleErrorTable)) :
    Leads G.p G.lib s (Returned G ⟨btcdAMD64BlockSanityBase, c.u, f, c.start, fs⟩ c.writes c.cost
      (BodyVerdict G c accept)) :=
  h.mono fun _ back => back.imp fun _ _ value =>
    ⟨⟨fun yes => absurd yes no, fun _ => value⟩, fun yes => absurd yes no⟩

set_option maxRecDepth 65536 in
/-- The function returns the error of a transaction. -/
theorem leads_sanityPass (room : SanityRoom G c) (st : SanityState G S c more e r m)
    (value : r 0 = ruleErrorTable) :
    Leads G.p G.lib ⟨0x7ca431#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockSanityBase, c.u, f, c.start, fs⟩ c.writes c.cost fun q _ =>
        q 0 = ruleErrorTable) := by
  sanity_open room st
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The function returns nil. -/
theorem leads_sanityNil (room : SanityRoom G c) (st : SanityState G S c more e r m)
    {accept : Prop} (yes : accept) :
    Leads G.p G.lib ⟨0x7ca7d8#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockSanityBase, c.u, f, c.start, fs⟩ c.writes c.cost
        (BodyVerdict G c accept)) := by
  sanity_open room st
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  xgo_run
  xgo_return
  exact ⟨.yes yes rfl, fun _ => ⟨_, boxes.fresh, boxes.caches⟩⟩

set_option maxRecDepth 65536 in
/-- The function starts the loop that checks each transaction. -/
theorem leads_eachStart {post : State → Prop} (room : SanityRoom G c)
    (st : SanityState G S c more e r m)
    (next : ∀ q g, SanityState G S c more e q m → q 0 = r 0 → q 3 = r 3 → q 1 = BitVec.ofNat 64 0 →
      Leads G.p G.lib ⟨0x7ca416#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7ca3fa#64, r, g, m, fs⟩ post := by
  sanity_open room st
  xgo_run 1142
  exact next _ _ (by xsanity_state) (by xtx_fact) (by xtx_fact) (by xtx_fact)

set_option maxRecDepth 65536 in
/-- The function starts the loop that counts the signature operations. -/
theorem leads_countStart {post : State → Prop} (room : SanityRoom G c)
    (st : SanityState G S c more e r m)
    (next : ∀ q g, SanityState G S c more e q m → q 0 = BitVec.ofNat 64 0 →
      q 2 = BitVec.ofNat 64 0 → q 1 = r 1 → Leads G.p G.lib ⟨0x7ca6ed#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7ca6d1#64, r, g, m, fs⟩ post := by
  sanity_open room st
  xgo_run 1869
  exact next _ _ (by xsanity_state) (by xtx_fact) (by xtx_fact) (by xtx_fact)

set_option maxRecDepth 65536 in
/-- The function checks the body of the block. -/
theorem leads_sanityBody (libs : SanityLibs G S V p times) (room : SanityRoom G c)
    (box : BlockBoxAt G S (c.u 0) b) (txs_ : c.txs = b.txs.val)
    (at_bs : ∀ i < c.txs.length,
      c.bs[i]? = some (S.data (S.data (c.u 0 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 32) (fits : b.LengthWithinLimits) {cap : Nat}
    (few : c.txs.length ≤ cap) (small : cap < 2 ^ 63)
    (st : SanityState G S c more (bodyCost G V c.txs) r m)
    (at0 : r 0 = S.data (c.u 0 + 72#64)) (at3 : r 3 = BitVec.ofNat 64 c.txs.length)
    (at1 : r 1 = BitVec.ofNat 64 cap) :
    Leads G.p G.lib ⟨0x7ca039#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockSanityBase, c.u, f, c.start, fs⟩ c.writes c.cost
        (BodyVerdict G c (BodyChecked b))) := by
  obtain ⟨rt, lib, sets, mlib, token, -, -, -, gl, types, types', -, -, opcodes⟩ := libs
  have items := box.txs
  rw [← txs_] at items
  obtain ⟨some, count, base⟩ := fits
  simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at count base
  rw [← txs_] at some count
  obtain ⟨tx, rest, shape⟩ := List.exists_cons_of_ne_nil some
  have length : c.txs.length = rest.length + 1 := by rw [shape, List.length_cons]
  have short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32 :=
    fun tx mem => by
      have := tx_size_le (b := b) (tx := tx) (txs_ ▸ mem)
      omega
  have scripts : ∀ tx ∈ c.txs, ShortScripts tx ∧ tx.strippedSize < 2 ^ 32 := fun tx mem => by
    have lt := (short tx mem).1
    have := script_size_le tx
    exact ⟨⟨fun i one => (this.1 i one).trans_lt lt, fun o one => (this.2 o one).trans_lt lt⟩,
      by omega⟩
  have paid : 4 * G.fee ≤ bodyCost G V c.txs := by rw [bodyCost]; omega
  refine leads_sanityFirst lib gl room shape items few small st at0 at3 at1
    (fun coinbase q g heap st slots_ saved_n saved_d at0 at3 at6 at2 at1 => ?_)
    fun no q g heap st => ?_
  swap
  · refine bodyVerdict_error (fun all => no ?_) (blockError_first rt gl room (st.less paid))
    have := all.first
    rwa [Block.FirstIsCoinbase, ← txs_, shape] at this
  have rows := items
  rw [shape] at rows
  obtain ⟨-, -, -, tail⟩ := rows_cons rows
  refine leads_sanityLater lib gl room (n := rest.length) (by omega) rest (i := 0) (by omega) st
    slots_ saved_n saved_d (rows_first ?_) rfl at6 at1 at0 at3 (fun no q g heap st => ?_)
    fun later q g heap st slots_ at0 at3 => ?_
  · cases rest with
    | nil => trivial
    | cons => rwa [at2 (by simp)]
  · refine bodyVerdict_error (fun all => no ?_) (blockError_later rt gl room (st.less paid))
    have := all.later
    rwa [Block.NoLaterCoinbase, ← txs_, shape] at this
  rw [bodyCost] at st
  refine leads_eachStart room st fun q g st same0 same3 at1 => ?_
  refine leads_sanityEach rt lib gl sets room (by omega) c.txs (i := 0) (by omega) st slots_
    (rows_first items) (fun tx mem => by have := (short tx mem).1; omega) (same0.trans at0) at1
    (same3.trans at3) (fun no q g heap st value => ?_) fun each q g heap st slots_ => ?_
  · exact bodyVerdict_error (fun all => no (txs_ ▸ all.each)) (leads_sanityPass room st value)
  refine leads_sanityRoot rt lib mlib types types' room box txs_ at_bs (by omega) (by omega)
    short st slots_ (fun no more q g heap st at_ => ?_) fun root more q g heap st slots_ => ?_
  · refine bodyVerdict_error (fun all => no (txs_ ▸ all.root)) (blockError_root rt gl types room
      (st.less (by omega)) ?_ ?_ at_)
    · exact box.msg.own.part (by region)
    · have shown := box.msg.shown
      region
  refine leads_sanityMap lib sets room st slots_ fun q g heap st slots_ at0 map => ?_
  refine leads_sanityUnique (N := c.txs.length) (i := 0) (ms := []) (taken := 0)
    (e := countsCost G c.txs + 4 * G.fee) rt sets mlib types types' room items at_bs (by omega)
    le_rfl (fun tx mem => (short tx mem).1) (by omega) ⟨st.less (by simp), slots_, Pool.nil,
      (fun _ mem => nomatch mem), by simpa using map⟩ at0 (by simp)
    (fun no more h q g heap st own shown far at_ => ?_)
    fun unique more q g heap st slots_ at1 => ?_
  · exact bodyVerdict_error (fun all => no (txs_ ▸ all.unique)) (blockError_double rt gl room
      (st.less (by omega)) own shown far at_)
  refine leads_countStart room st fun q g st at0 at2 same1 => ?_
  refine leads_sanitySigOps rt token opcodes room (by omega) c.txs (i := 0) (done := 0) (by omega)
    st slots_ (rows_first items) scripts at0 at2 (same1.trans at1) (by decide)
    (fun no q g heap st => ?_) fun sigs q g heap st => ?_
  · refine bodyVerdict_error (fun all => ?_) (blockError_sigOps rt gl room st)
    have := all.sigOps
    rw [Consensus.LegacySigOpCountWithinLimit, ← txs_] at this
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockSigOpsCost] at this
    omega
  refine leads_sanityNil room st ⟨⟨txs_ ▸ some, ?_, ?_⟩, ?_, ?_, fun tx mem => each tx (txs_ ▸ mem),
    txs_ ▸ root, txs_ ▸ unique, ?_⟩
  · simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight, ← txs_]
    omega
  · simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight]
    omega
  · rwa [Block.FirstIsCoinbase, ← txs_, shape]
  · rwa [Block.NoLaterCoinbase, ← txs_, shape]
  · rw [Consensus.LegacySigOpCountWithinLimit, ← txs_]
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockSigOpsCost]
    omega

end BtcLean.Impl.ISA.X86.Chain
