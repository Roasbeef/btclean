import BtcLean.Impl.ISA.RV64.Parse.StreamRead
import BtcLean.Impl.ISA.RV64.Parse.WordRead
import BtcLean.Impl.ISA.X86.Parse.TxDraft
import BtcLean.Impl.ISA.X86.Parse.TxFail

/-!
  # The lock time of a transaction on x86-64

  The reader of the lock time is inside the reader of the transaction. It takes
  four bytes from the stream and empties the stream when none is left.

  Checked claims:
  * `txTime`: the code reaches the call of the constructor with the lock time on
    the stack, or throws when fewer than four bytes are left.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part part_slice shown_slice changes_copy
  copy_keep changes_parts)
open BtcLean.Impl.ISA.RV64.Parse (Room StreamAt StreamBlock PairAt Made fullLayout outputLayout
  vectorLayout scriptRoom streamLimit word32_none word32_some failRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b q : Word}
  {size c most : Nat} {ver : UInt32} {tail rest : List UInt8} {xs : List SegwitInput}
  {ys : List TxOut} {make : UInt32 → Tx} {m heap : Memory} {r u : Nat → Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- The lock time and the arguments of the constructor. -/
theorem txTime (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (s : TxDraft p lib H fs kind v l r m a b size q ver most tail c rest xs ys make u heap)
    (room : Room H heap (failRoom + 1)) :
    Leads p lib ⟨coreAMD64ReadTxBase + 481#64, u, g, heap, fs⟩ fun t =>
      (∃ time rest', Codec.decode (α := UInt32) rest = some (time, rest') ∧
        rest'.length ≤ rest.length ∧ t.pc = coreAMD64TakeTxBase ∧ t.fsBase = fs ∧
        t.regs 4 = r 4 - 320#64 ∧ readLE t.mem (r 4 - 320#64) 8 = coreAMD64ReadTxBase + 575#64 ∧
        t.regs 5 = q + 16#64 ∧ t.regs 7 = q + 16#64 ∧
        t.regs 6 = r 4 - 120#64 ∧ Forward t.regs ∧
        TxMid p lib H fs kind v l r m a b size q ver c rest' t.mem ∧
        Made H (vectorLayout fullLayout) (H.taken m) (r 4 - 120#64) xs t.mem ∧
        Made H (vectorLayout outputLayout) (H.taken m) (r 4 - 96#64) ys t.mem ∧
        readLE t.mem (r 4 - 68#64) 4 = time.toBitVec.setWidth 64) ∨
      (Codec.decode (α := UInt32) rest = none ∧ Thrown t) := by
  have mid := s.mid
  have ⟨env, frame, feed, pair, since, argument, outPlace, inPlace, here, there, version⟩ := mid
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨⟨object, data, off, limit⟩, objectTaken, dataTaken, pos, fit, first, last, next,
    spells⟩ := feed
  change Owned (reads p) (writes p) 8 (a, 32) at object
  change Shown (reads p) 1 (b, size) at data
  have ⟨pairShown, pairTaken, target⟩ := pair
  have second : Span (reads p) (r 7 + 8#64) 8 :=
    (shown_slice (o := 8) (k := 8) pairShown (by decide)).read
  unfold streamLimit at limit
  have u4 := s.u4
  have df := s.df
  have code' := code .readTx
  x_run code'
  refine leads_branch (fun h => by bv_omega) fun _ => ?_
  x_run code'
  refine leads_branch (fun h => ?_) fun h => ?_
  · have few : rest.length < 4 := by bv_omega
    refine (txNoTime env site.stack (taken_part (since.owned owns.stack) (by region)) room
      (by x_fact) (by x_fact)).mono fun t thrown => .inr ⟨word32_none few, thrown⟩
  · have enough : 4 ≤ rest.length := by bv_omega
    obtain ⟨time, decoded, value⟩ := word32_some enough
    have word : readLE heap (b + BitVec.ofNat 64 pos) 4 = time.toBitVec.setWidth 64 :=
      value _ _ (spells.take 4)
    have src : Span (reads p) (b + BitVec.ofNat 64 pos) 4 :=
      (shown_slice (o := pos) (k := 4) data (by omega)).read
    have finish {w : Nat → Word} {g' : Flags} {out : Memory} {k : Nat}
        (stores : Changes [(a, 32), (r 4 - 68#64, 4), (r 4 - 320#64, 8)] heap out)
        (start : readLE out a 8 = b)
        (end_ : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (k + (rest.length - 4)))
        (at_ : readLE out (a + 24#64) 8 = BitVec.ofNat 64 k)
        (place : k = pos + 4 ∨ k = 0 ∧ rest.length = 4)
        (lock : readLE out (r 4 - 68#64) 4 = time.toBitVec.setWidth 64)
        (w4 : w 4 = r 4 - 320#64) (w5 : w 5 = q + 16#64) (w7 : w 7 = q + 16#64)
        (w6 : w 6 = r 4 - 120#64) (forward : Forward w) (env' : ParseHost p lib H fs kind v out)
        (link : readLE out (r 4 - 320#64) 8 = coreAMD64ReadTxBase + 575#64) :
        Leads p lib ⟨coreAMD64TakeTxBase, w, g', out, fs⟩ fun t =>
          (∃ time rest', Codec.decode (α := UInt32) rest = some (time, rest') ∧
            rest'.length ≤ rest.length ∧ t.pc = coreAMD64TakeTxBase ∧ t.fsBase = fs ∧
            t.regs 4 = r 4 - 320#64 ∧ readLE t.mem (r 4 - 320#64) 8 = coreAMD64ReadTxBase + 575#64 ∧
        t.regs 5 = q + 16#64 ∧ t.regs 7 = q + 16#64 ∧
            t.regs 6 = r 4 - 120#64 ∧ Forward t.regs ∧
            TxMid p lib H fs kind v l r m a b size q ver c rest' t.mem ∧
            Made H (vectorLayout fullLayout) (H.taken m) (r 4 - 120#64) xs t.mem ∧
            Made H (vectorLayout outputLayout) (H.taken m) (r 4 - 96#64) ys t.mem ∧
            readLE t.mem (r 4 - 68#64) 4 = time.toBitVec.setWidth 64) ∨
          (Codec.decode (α := UInt32) rest = none ∧ Thrown t) := by
      have low := since.owned owns.stack
      have place' : Part (r 4 - 68#64, 4) (r 4 - 4824#64, 4832) := by region
      have step := Since.changes (H := H) stores
        (by simpa using ⟨objectTaken, taken_part low (b := r 4 - 68#64) (k := 4) (by region),
          taken_part low (b := r 4 - 320#64) (k := 8) (by region)⟩)
      have block : Copy heap out b b size := changes_copy stores
        (by simpa using ⟨off,
          two.mono (show Part (r 4 - 68#64, 4) (r 4 - 4920#64, 4928) by region),
          two.mono (show Part (r 4 - 320#64, 8) (r 4 - 4920#64, 4928) by region)⟩)
      have feed' : StreamAt (user p) H a b size (rest.drop 4) out :=
        StreamBlock.advance ⟨object, data, off, limit⟩ spells fit enough block
          (step.owned objectTaken) (step.owned dataTaken) start end_ at_ place
      have inside : Covered [(a, 32), (r 4 - 68#64, 4), (r 4 - 320#64, 8)]
          [(a, 32), (r 4 - 4824#64, 4832)] := by
        simpa [Covered] using ⟨.inl .refl, .inr (by region), .inr (by region)⟩
      have mine : ∀ t ∈ [(a, 32), (r 4 - 68#64, 4), (r 4 - 320#64, 8)],
          ∀ y, Hits t y → H.taken m y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨fun y hit => owns.stream.hit (r := (a, 32)) hit,
          fun y hit => (taken_part owns.stack (b := r 4 - 68#64) (k := 4) (by region)).hit
            (r := (r 4 - 68#64, 4)) hit,
          fun y hit => (taken_part owns.stack (b := r 4 - 320#64) (k := 8) (by region)).hit
            (r := (r 4 - 320#64, 8)) hit⟩
      have head (d : Word) (part : Part (d, 24) (r 4 - 4920#64, 4928))
          (gap : Apart (r 4 - 68#64, 4) (d, 24)) (call : Apart (r 4 - 320#64, 8) (d, 24)) :
          Copy heap out d d 24 :=
        step.copy (taken_part low part) (fun x mem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl
          · exact one.symm.mono_right part
          · exact gap
          · exact call)
      have next := mid.next site owns step env' feed' inside
        (by simpa using ⟨one.symm.mono_right (by region), by region, by region⟩)
        (by simpa using ⟨one.symm.mono_right (by region), by region, by region⟩)
        (by simpa using ⟨one.symm.mono_right (by region), by region, by region⟩)
        (by simpa using ⟨one.symm.mono_right (by region), by region, by region⟩)
      refine .done (.inl ⟨time, rest.drop 4, decoded, by simp, rfl, rfl, w4, link, w5, w7, w6,
        forward, next, ?_, ?_, lock⟩)
      · exact s.ins.since step mine (.copy (head _ (by region) (by region) (by region)))
      · exact s.outs.since step mine (.copy (head _ (by region) (by region) (by region)))
    x_run code'
    refine leads_branch (fun h => ?_) fun h => ?_
    · have full : rest.length = 4 := by bv_omega
      x_run code'
      refine leads_branch (fun e => by bv_omega) fun _ => ?_
      x_run code'
      refine finish (k := 0) (by region) (by x_fact)
        (by rw [show 0 + (rest.length - 4) = 0 by omega]; x_fact) (by x_fact)
        (.inr ⟨rfl, full⟩) (by x_fact; bv_omega) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) env (by x_fact; rfl)
    · x_run code'
      refine finish (k := pos + 4) (by region) (by x_fact) ?_ ?_ (.inl rfl) (by x_fact; bv_omega)
        (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) env (by x_fact; rfl)
      · rw [show pos + 4 + (rest.length - 4) = pos + rest.length by omega]
        x_fact
      · rw [BitVec.ofNat_add]
        x_fact

end BtcLean.Impl.ISA.X86.Parse
