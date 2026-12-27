import BtcLean.Impl.ISA.BlockRules.BodyCheck
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockWeight
import BtcLean.Impl.ISA.X86.Chain.BtcdHeaderSanity
import BtcLean.Impl.ISA.X86.Chain.SanityLibs

/-!
  # The start of btcd's checkBlockSanity on x86-64

  The function checks the header with CheckBlockHeaderSanity. Then it looks at
  the number of transactions and at the size of the block without witnesses.

  Checked claims:
  * `leads_sanityFront`: the function goes on with the transactions exactly if
    the header passes and the length is within the limits.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given SetView Caches BigAt boxCells count_lt)
open BtcLean.Impl.ISA.RV64.Chain (SanityVerdict)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {r : Nat → Word} {m : Memory} {bs : List Word}
  {txs : List Tx} {hs : List (Word × Nat)} {d p fs : Word} {len cap cost e : Nat} {limit : Int}
  {times : Nat → Prop} {b : BtcLean.Block} {f f₀ : Flags}

/-- The run that a call with these registers and this memory starts. -/
abbrev sanityCall (r : Nat → Word) (m : Memory) (bs : List Word) (txs : List Tx)
    (hs : List (Word × Nat)) (cost : Nat) : SanityCall :=
  ⟨r, m, [(r 4 + 8#64, 40)] ++ boxCells bs, cost, bs, txs, hs⟩

set_option maxRecDepth 65536 in
/-- The function sets up its frame. -/
theorem leads_sanityStart {post : State → Prop} (code : SanityCode G m)
    (ready : Ready G S r m ([(r 4 + 8#64, 40)] ++ boxCells bs) hs (G.deep + 592 + 584) cost)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40))
    (shown : Shown (reads G.p) 8 (r 0, 8)) (own : Within S.I (r 0, 8))
    (shown' : Shown (reads G.p) 8 (S.data (r 0), 128))
    (caches : List.Forall₂ (Caches G.base m hs) bs txs)
    (next : SanityRoom G (sanityCall r m bs txs hs cost) → ∀ q g heap,
      SanityState G S (sanityCall r m bs txs hs cost) [] cost q heap → q 0 = S.data (r 0) →
      q 3 = r 3 → q 1 = r 1 → q 7 = r 7 → q 6 = r 6 →
      Leads G.p G.lib ⟨0x7c2aa3#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64BlockSanityBase, r, f, m, fs⟩ post := by
  obtain ⟨code, sizes, merkle, sigOps, header, work, time⟩ := code
  have entered := ready.enter_boxes (d := G.deep + 592) (n := 584) caches (by omega) (by decide) rfl
  xgo_start 576
  simp only [subLiteral] at entered
  have fa : Away (r 4 + 18446744073709551032#64, 584) [(r 4 + 8#64, 40), (r 4, 8)] :=
    away_cons (away _ (.head _)) (away_cons
      (away _ (.tail _ (List.mem_append_right _ (.head _)))) away_nil)
  have cells : Away (r 4, 8) (boxCells bs) := fun s mem => clear s (.tail _ mem)
  clear now away clear
  obtain ⟨now, boxes⟩ := entered
  replace skirts := now.skirts
  xgo_run 67
  exact next ⟨frame, args, below, top, link, thread, ⟨low_zero, high_zero⟩, cells⟩ _ _ _
    (by xsanity_state) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)

set_option maxRecDepth 65536 in
/-- The function checks the header and the length of the block. -/
theorem leads_sanityHead {post : State → Prop} {c : SanityCall}
    {more : List (Word × Nat)} (libs : SanityLibs G S V p times) (room : SanityRoom G c)
    (at_ : BlockAt G S (S.data (c.u 0)) b) (max : BigAt G.base S (r 3) d len cap limit)
    (size : b.size < 2 ^ 32) (st : SanityState G S c more (16 * G.fee + e) r m)
    (at0 : r 0 = S.data (c.u 0)) (source : r 1 = 0xb00940#64) (clock : r 7 = p)
    (fail : ∀ s error, SanityVerdict limit b.header (r 6 &&& 2#64 == 0#64) times error →
      (error = none → ¬b.LengthWithinLimits) →
      Returned G ⟨btcdAMD64BlockSanityBase, c.u, f₀, c.start, fs⟩ c.writes c.cost
        (fun q _ => q 0 = ruleErrorTable) s → post s)
    (next : SanityVerdict limit b.header (r 6 &&& 2#64 == 0#64) times none →
      b.LengthWithinLimits → ∀ q g heap, SanityState G S c more e q heap →
      Leads G.p G.lib ⟨0x7c2aec#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c2aa3#64, r, f, m, fs⟩ post := by
  have reject {s : State} {error : Option Nat}
      (verdict : SanityVerdict limit b.header (r 6 &&& 2#64 == 0#64) times error)
      (no : error = none → ¬b.LengthWithinLimits)
      (h : Leads G.p G.lib s (Returned G ⟨btcdAMD64BlockSanityBase, c.u, f₀, c.start, fs⟩
        c.writes c.cost fun q _ => q 0 = ruleErrorTable)) : Leads G.p G.lib s post :=
    h.mono fun s back => fail s error verdict no back
  clear fail
  sanity_open room st
  have rt := libs.rt
  have gl := libs.gl
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  have shown := at_.shown
  have own := at_.own
  xgo_run
  xgo_boxes leads_headerSanity (h := b.header) rt libs.big libs.hashes libs.clock work header time
    libs.types libs.tables libs.globals with q heap ⟨error, verdict, result⟩
  · exact at_.header
  have type := result.type
  by_cases bad : error = none
  swap
  · rw [ite_eq_right bad] at type
    xgo_run
    refine reject verdict (fun none => absurd none bad) ?_
    xgo_return
  rw [ite_eq_left bad] at type
  subst bad
  have len := at_.count.len
  have lt := at_.count.small
  simp only [BitVec.add_assoc, addLiterals] at len
  xgo_run
  have zero : BitVec.ofNat 64 b.txs.val.length = 0#64 ↔ b.txs.val = [] := by
    rw [← List.length_eq_zero_iff]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  by_cases empty : b.txs.val = []
  · rw [ite_eq_left (zero.mpr empty)]
    exact reject verdict (fun _ fits => fits.1 empty) (blockError_none (more := more) rt gl room
      (by xsanity_state))
  rw [ite_eq_right (zero.not.mpr empty)]
  xgo_run
  have over {n : Nat} (lt : n < 2 ^ 63) : 1000000 < (BitVec.ofNat 64 n).toInt ↔ 1000000 < n :=
    count_lt (a := 1000000) (by decide) lt
  by_cases many : 1000000 < b.txs.val.length
  · rw [ite_eq_left ((over lt).mpr many)]
    refine reject verdict (fun _ fits => ?_) (blockError_count (more := more) rt gl room
      (by xsanity_state))
    have := fits.2.1
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at this
    omega
  rw [ite_eq_right ((over lt).not.mpr many)]
  xgo_run
  xgo_boxes leads_blockBaseSize (b := b) with q heap stripped
  have bound : b.strippedSize ≤ b.size := b.strippedSize_le_size
  xgo_run
  by_cases large : 1000000 < b.strippedSize
  · rw [ite_eq_left ((over (by omega)).mpr large)]
    refine reject verdict (fun _ fits => ?_) (blockError_size (more := more) rt gl room
      (by xsanity_state))
    have := fits.2.2
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at this
    omega
  rw [ite_eq_right ((over (by omega)).not.mpr large)]
  refine next verdict ⟨empty, ?_, ?_⟩ _ _ _ (by xsanity_state)
  all_goals
    simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight]
    omega

/-- The function checks the header and the length of the block. -/
theorem leads_sanityFront {post : State → Prop} (libs : SanityLibs G S V p times)
    (code : SanityCode G m)
    (ready : Ready G S r m ([(r 4 + 8#64, 40)] ++ boxCells bs) hs (G.deep + 592 + 584)
      (16 * G.fee + e))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40))
    (shown : Shown (reads G.p) 8 (r 0, 8)) (own : Within S.I (r 0, 8))
    (at_ : BlockAt G S (S.data (r 0)) b) (max : BigAt G.base S (r 3) d len cap limit)
    (source : r 1 = 0xb00940#64) (clock : r 7 = p) (size : b.size < 2 ^ 32)
    (caches : List.Forall₂ (Caches G.base m hs) bs txs)
    (fail : ∀ s error, SanityVerdict limit b.header (r 6 &&& 2#64 == 0#64) times error →
      (error = none → ¬b.LengthWithinLimits) →
      Returned G ⟨btcdAMD64BlockSanityBase, r, f, m, fs⟩ ([(r 4 + 8#64, 40)] ++ boxCells bs)
        (16 * G.fee + e) (fun q _ => q 0 = ruleErrorTable) s → post s)
    (next : SanityVerdict limit b.header (r 6 &&& 2#64 == 0#64) times none →
      b.LengthWithinLimits → SanityRoom G (sanityCall r m bs txs hs (16 * G.fee + e)) →
      ∀ q g heap, SanityState G S (sanityCall r m bs txs hs (16 * G.fee + e)) [] e q heap →
      Leads G.p G.lib ⟨0x7c2aec#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64BlockSanityBase, r, f, m, fs⟩ post := by
  refine leads_sanityStart code ready args shown own at_.shown caches
    fun room q g heap st at0 at3 at1 at7 at6 => ?_
  rw [← at3] at max
  rw [← at6] at fail next
  exact leads_sanityHead libs room at_ max size st at0 (at1.trans source) (at7.trans clock) fail
    fun ok fits => next ok fits room

end BtcLean.Impl.ISA.X86.Chain
