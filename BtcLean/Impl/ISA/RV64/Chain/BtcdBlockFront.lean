import BtcLean.Impl.ISA.BlockRules.BodyCheck
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockWeight
import BtcLean.Impl.ISA.RV64.Chain.SanityLibs

/-!
  # The start of btcd's checkBlockSanity on RV64

  The function checks the header with CheckBlockHeaderSanity. Then it looks at
  the number of transactions and at the size of the block without witnesses.

  Checked claims:
  * `leads_sanityFront`: the function goes on with the transactions exactly if
    the header passes and the length is within the limits.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {r : Nat → Word} {m : Memory} {bs : List Word}
  {txs : List Tx} {hs : List (Word × Nat)} {d p : Word} {len cap cost e : Nat} {limit : Int}
  {times : Nat → Prop} {b : BtcLean.Block}

/-- The run that a call with these registers and this memory starts. -/
def sanityCall (r : Nat → Word) (m : Memory) (bs : List Word) (txs : List Tx)
    (hs : List (Word × Nat)) (cost : Nat) : SanityCall where
  A := ⟨r 2, [(r 2 + 8#64, 40)] ++ boxCells bs, cost, m⟩
  r := r
  sp := r 2 + 18446744073709551040#64
  bs := bs
  txs := txs
  hs := hs

set_option maxRecDepth 65536 in
/-- The function sets up its frame. -/
theorem leads_sanityStart {post : Btcd.RiscV.State → Prop} (code : SanityCode G m)
    (ready : Ready G S r m ([(r 2 + 8#64, 40)] ++ boxCells bs) hs (G.deep + 584 + 576) cost)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (shown : Shown G.p.readable 8 (r 10, 8)) (own : Within S.I (r 10, 8))
    (shown' : Shown G.p.readable 8 (S.data (r 10), 128))
    (caches : List.Forall₂ (Caches G m hs) bs txs)
    (next : SanityRoom G (sanityCall r m bs txs hs cost) → ∀ q heap,
      SanityState G S (sanityCall r m bs txs hs cost) [] cost q heap → q 10 = S.data (r 10) →
      q 11 = r 11 → q 12 = r 12 → q 13 = r 13 → q 14 = r 14 →
      Leads G.p G.lib ⟨0x2fa35a#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BlockSanityBase, r, m⟩ post := by
  obtain ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩ := code
  have entered := ready.enter_boxes (d := G.deep + 584) (n := 576) caches (by omega) (by decide) rfl
  go_start 576
  simp only [subLiteral] at entered
  have fa : Away (r 2 + 18446744073709551040#64, 576) [(r 2 + 8#64, 40)] := fun s mem =>
    away s (List.mem_append_left _ (List.mem_append_left (boxCells bs) mem))
  clear now away
  obtain ⟨now, boxes⟩ := entered
  replace skirts := now.skirts
  go_run 74
  refine next ⟨?_, ?_, ?_, rfl, link, ‹r 27 = G.thread›⟩ _ _ ⟨?_, ?_, ⟨jumps, code, sizes, merkle,
    sigOps, header, work, time⟩, rfl, by tx_fact, ?_, ?_, ?_⟩ (by tx_fact) (by tx_fact) (by tx_fact)
    (by tx_fact) (by tx_fact)
  all_goals
    dsimp only [sanityCall]
    try simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero]
  · exact frame
  · exact args
  · go_state
  · exact boxes_stores boxes now (by region) (by region)
  all_goals tx_fact

set_option maxRecDepth 65536 in
/-- The function checks the header and the length of the block. -/
theorem leads_sanityHead {post : Btcd.RiscV.State → Prop} {c : SanityCall}
    {more : List (Word × Nat)} (libs : SanityLibs G S V p times) (room : SanityRoom G c)
    (at_ : BlockAt G S (S.data (c.r 10)) b) (max : BigAt G S (r 11) d len cap limit)
    (size : b.size < 2 ^ 32) (st : SanityState G S c more (16 * G.fee + e) r m)
    (at10 : r 10 = S.data (c.r 10)) (source : r 12 = 0x5ebc50#64) (clock : r 13 = p)
    (fail : ∀ s error, SanityVerdict limit b.header (r 14 &&& 2#64 == 0#64) times error →
      (error = none → ¬b.LengthWithinLimits) →
      Returned G ⟨btcdRV64BlockSanityBase, c.r, c.A.mem⟩ c.A.writes c.A.cost
        (fun q _ => q 10 = ruleErrorTable) s → post s)
    (next : SanityVerdict limit b.header (r 14 &&& 2#64 == 0#64) times none →
      b.LengthWithinLimits → ∀ q heap, SanityState G S c more e q heap →
      Leads G.p G.lib ⟨0x2fa388#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fa35a#64, r, m⟩ post := by
  obtain ⟨rt, lib, sets, msg, token, big, hashes, clocks, gl, types, types', tables, globals,
    lengths, opcodes⟩ := libs
  obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
    self, msg_⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have shown := at_.shown
  have own := at_.own
  go_run
  go_boxes leads_headerSanity (h := b.header) rt big hashes clocks jumps work header time types
    tables globals with q heap ⟨error, verdict, result⟩
  · exact at_.header
  have reject {s : Btcd.RiscV.State} (no : error = none → ¬b.LengthWithinLimits)
      (h : Leads G.p G.lib s (Returned G ⟨btcdRV64BlockSanityBase, c.r, c.A.mem⟩ c.A.writes c.A.cost
        fun q _ => q 10 = ruleErrorTable)) : Leads G.p G.lib s post :=
    h.mono fun s back => fail s error verdict no back
  have type := result.type
  by_cases bad : error = none
  swap
  · rw [ite_eq_right bad] at type
    go_run
    exact reject (fun none => absurd none bad) (room.leave now (by region) (by tx_fact)
      (by tx_fact) (by tx_fact) (by tx_fact))
  rw [ite_eq_left bad] at type
  subst bad
  have len := at_.count.len
  have lt := at_.count.small
  simp only [BitVec.add_assoc, addLiterals] at len
  go_run
  have zero : BitVec.ofNat 64 b.txs.val.length = 0#64 ↔ b.txs.val = [] := by
    rw [← List.length_eq_zero_iff]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  by_cases empty : b.txs.val = []
  · rw [ite_eq_left (zero.mpr empty)]
    exact reject (fun _ fits => fits.1 empty) (blockError_none (more := more) rt gl room
      (by sanity_state))
  rw [ite_eq_right (zero.not.mpr empty)]
  go_run
  have over {n : Nat} (lt : n < 2 ^ 63) : 1000000 < (BitVec.ofNat 64 n).toInt ↔ 1000000 < n :=
    count_lt (a := 1000000) (by decide) lt
  by_cases many : 1000000 < b.txs.val.length
  · rw [ite_eq_left ((over lt).mpr many)]
    refine reject (fun _ fits => ?_) (blockError_count (more := more) rt gl room (by sanity_state))
    have := fits.2.1
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at this
    omega
  rw [ite_eq_right ((over lt).not.mpr many)]
  go_run
  go_boxes leads_blockBaseSize (b := b) with q heap stripped
  have bound : b.strippedSize ≤ b.size := b.strippedSize_le_size
  go_run
  by_cases large : 1000000 < b.strippedSize
  · rw [ite_eq_left ((over (by omega)).mpr large)]
    refine reject (fun _ fits => ?_) (blockError_size (more := more) rt gl room (by sanity_state))
    have := fits.2.2
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at this
    omega
  rw [ite_eq_right ((over (by omega)).not.mpr large)]
  refine next verdict ⟨empty, ?_, ?_⟩ _ _ (by sanity_state)
  all_goals
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight]
    omega

/-- The function checks the header and the length of the block. -/
theorem leads_sanityFront {post : Btcd.RiscV.State → Prop} (libs : SanityLibs G S V p times)
    (code : SanityCode G m)
    (ready : Ready G S r m ([(r 2 + 8#64, 40)] ++ boxCells bs) hs (G.deep + 584 + 576)
      (16 * G.fee + e))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (shown : Shown G.p.readable 8 (r 10, 8)) (own : Within S.I (r 10, 8))
    (at_ : BlockAt G S (S.data (r 10)) b) (max : BigAt G S (r 11) d len cap limit)
    (source : r 12 = 0x5ebc50#64) (clock : r 13 = p) (size : b.size < 2 ^ 32)
    (caches : List.Forall₂ (Caches G m hs) bs txs)
    (fail : ∀ s error, SanityVerdict limit b.header (r 14 &&& 2#64 == 0#64) times error →
      (error = none → ¬b.LengthWithinLimits) →
      Returned G ⟨btcdRV64BlockSanityBase, r, m⟩ ([(r 2 + 8#64, 40)] ++ boxCells bs)
        (16 * G.fee + e) (fun q _ => q 10 = ruleErrorTable) s → post s)
    (next : SanityVerdict limit b.header (r 14 &&& 2#64 == 0#64) times none →
      b.LengthWithinLimits → SanityRoom G (sanityCall r m bs txs hs (16 * G.fee + e)) →
      ∀ q heap, SanityState G S (sanityCall r m bs txs hs (16 * G.fee + e)) [] e q heap →
      Leads G.p G.lib ⟨0x2fa388#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BlockSanityBase, r, m⟩ post := by
  refine leads_sanityStart code ready args shown own at_.shown caches
    fun room q heap st at10 at11 at12 at13 at14 => ?_
  rw [← at11] at max
  rw [← at14] at fail next
  exact leads_sanityHead libs room at_ max size st at10 (at12.trans source) (at13.trans clock) fail
    fun ok fits => next ok fits room

end BtcLean.Impl.ISA.RV64.Chain
