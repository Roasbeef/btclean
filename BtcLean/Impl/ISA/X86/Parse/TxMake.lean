import BtcLean.Impl.ISA.RV64.Parse.MadeRaw
import BtcLean.Impl.ISA.RV64.Parse.RowsGrow
import BtcLean.Impl.ISA.X86.Parse.TakeTx
import BtcLean.Impl.ISA.X86.Parse.TxMid

/-!
  # The call of the constructor at the end of the reader on x86-64

  The reader of a transaction passes the parts on its stack to the constructor of
  `CTransaction`, which builds the finished object in the shared block.

  Checked claims:
  * `txMake`: the constructor leaves a finished transaction in the shared block
    and clears the parts on the stack.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part part_slice)
open BtcLean.Impl.ISA.RV64.Parse (Made RowBlock Cleared TxFits StreamAt rawLayout txLayout
  fullLayout outputLayout vectorLayout made_raw)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- The constructor has returned. The finished transaction is in the shared
block at `q` and the two vectors on the stack are cleared. -/
structure TxBuilt (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (q : Word) (rest : List UInt8)
    (tx : Tx) (S : List (Word × Nat)) (heap : Memory) (t : State) : Prop where
  /-- The place in the code. -/
  at_ : t.pc = coreAMD64ReadTxBase + 575#64
  /-- The segment. -/
  tls : t.fsBase = fs
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H fs kind v t.mem
  /-- The saved registers. -/
  frame : ReaderFrame r v l t.mem
  /-- The stream. -/
  feed : StreamAt (user p) H a b size rest t.mem
  /-- What has changed. -/
  since : Since H [] S 0 heap t.mem
  /-- The parts have left the frame. -/
  gone : Cleared (r 4 - 120#64) t.mem
  /-- The finished transaction. -/
  made : Made H txLayout (H.taken m) (q + 16#64) tx t.mem
  /-- The address of the shared block. -/
  here : readLE t.mem (r 4 - 240#64) 8 = q
  /-- The address of the shared pointer. -/
  there : readLE t.mem (r 4 - 232#64) 8 = r 6
  /-- The stack pointer. -/
  u4 : t.regs 4 = r 4 - 312#64
  /-- The register that holds the address of the transaction. -/
  u5 : t.regs 5 = q + 16#64
  /-- The direction flag is clear. -/
  df : Forward t.regs

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b q : Word}
  {size c : Nat} {ver time : UInt32} {rest : List UInt8} {xs : List SegwitInput}
  {ys : List TxOut} {tx : Tx} {m0 m heap : Memory} {r u : Nat → Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- The call of the constructor. -/
theorem txMake (site : TxSite p r l a b size)
    (owns0 : ReaderOwns H r a b (r 6) size 4920 4928 16 m0)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m) (block : RowBlock H m0 q 144 m)
    (s : TxMid p lib H fs kind v l r m a b size q ver c rest heap)
    (ins : Made H (vectorLayout fullLayout) (H.taken m) (r 4 - 120#64) xs heap)
    (outs : Made H (vectorLayout outputLayout) (H.taken m) (r 4 - 96#64) ys heap)
    (lock : readLE heap (r 4 - 68#64) 4 = time.toBitVec.setWidth 64)
    (fits : TxFits tx ver xs ys time) (short : (Codec.encode tx).length < 2 ^ 32)
    (u4 : u 4 = r 4 - 320#64) (u7 : u 7 = q + 16#64) (u6 : u 6 = r 4 - 120#64)
    (u5 : u 5 = q + 16#64) (df : Forward u)
    (back : readLE heap (r 4 - 320#64) 8 = coreAMD64ReadTxBase + 575#64) :
    Leads p lib ⟨coreAMD64TakeTxBase, u, g, heap, fs⟩
      (TxBuilt p lib H fs kind v l r m a b size q rest tx
        [(q + 16#64, 128), (r 4 - 4920#64, 4920)] heap) := by
  have env := s.env
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have offStack := block.apart owns0.stack
  have offStream := block.apart owns0.stream
  have offBytes := block.apart owns0.bytes
  have low := s.since.owned owns.stack
  have object1 := s.since.owned block.taken
  have raw : Made H rawLayout (H.taken m) (r 4 - 120#64) tx heap := made_raw ins
    (by rwa [show r 4 - 120#64 + 24#64 = r 4 - 96#64 by bv_omega])
    (by
      rw [show r 4 - 120#64 + 48#64 = r 4 - 72#64 by bv_omega]
      exact s.version)
    (by rwa [show r 4 - 120#64 + 52#64 = r 4 - 68#64 by bv_omega]) fits
  have inner : Part (q + 16#64, 128) (q, 144) := part_slice (o := 16) (by decide)
  have ownInner := taken_part object1 inner
  have object : Owned (reads p) (writes p) 8 (q + 16#64, 128) := by
    have := block.owned
    change Owned (reads p) (writes p) 8 (q, 144) at this
    region
  have offInner := offStack.mono inner
  have call : TakeSite p u (readLE heap (u 4) 8) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u4, back]
      unfold Canonical
      decide
    · rw [u4]
      region
    · rw [u7]
      exact object
    · rw [u6]
      region
    · rw [u4, u7]
      region
    · rw [u4, u6]
      region
    · rw [u6, u7]
      region
  have ⟨host, _, _, _, _, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  refine ((leads_takeTx (H := H) (far := H.taken m) (tx := tx) (f := g) env.hashing call df
    (by rw [u6]; exact raw) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      rw [u4, u7, u6]
      exact ⟨taken_part low (by region), ownInner, taken_part low (by region)⟩) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      rw [u4, u7, u6]
      exact ⟨fun y hit => owns.stack.hit (r := (r 4 - 4920#64, 4928))
          ((show Part (r 4 - 320#64 - 4568#64, 4568) (r 4 - 4920#64, 4928) by region) y hit),
        fun y hit => block.taken.hit (inner y hit),
        fun y hit => owns.stack.hit (r := (r 4 - 4920#64, 4928))
          ((show Part (r 4 - 120#64, 56) (r 4 - 4920#64, 4928) by region) y hit)⟩)
    short).frozen keep).bind fun t ⟨done, frozen⟩ => ?_
  obtain ⟨pc, w, g1, m2, f1⟩ := t
  have ⟨at_, top, kept, tls, forward, changes, gone, made⟩ := done
  dsimp only at at_ top kept tls forward changes gone made
  subst tls
  change Changes [(u 4 - 4568#64, 4568), (u 7, 128), (u 6, 56)] heap m2 at changes
  rw [u4, back] at at_
  rw [u6] at gone
  rw [u7] at made
  rw [u4, u7, u6] at changes
  have stores : Changes [(q + 16#64, 128), (r 4 - 4920#64, 4920)] heap m2 := by region
  have step := Since.changes (H := H) stores (by simpa using ⟨ownInner, taken_part low (by region)⟩)
  have fine := Since.changes (H := H) changes (by
    simpa using ⟨taken_part low (by region), ownInner, taken_part low (by region)⟩)
  have still (d : Word) (k : Nat) (part : Part (d, k) (r 4 - 4920#64, 4928))
      (one : Apart (r 4 - 320#64 - 4568#64, 4568) (d, k)) (two : Apart (r 4 - 120#64, 56) (d, k)) :
      Copy heap m2 d d k :=
    fine.copy (taken_part low part) (by
      simpa using ⟨one, (offStack.mono inner).mono_right part, two⟩)
  have pushed := still (r 4 - 64#64) 72 (by region) (by region) (by region)
  have slots := still (r 4 - 312#64) 88 (by region) (by region) (by region)
  have saved : ReaderFrame r v l m2 := by
    have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := s.frame
    constructor <;> x_fact
  have part : Part (r 4 - 4920#64, 4920) (r 4 - 4920#64, 4928) := by region
  refine .done ⟨at_, rfl, env.frozen frozen, saved, s.feed.since step
      (by simpa using ⟨offStream.mono inner, one.mono part⟩)
      (by simpa using ⟨offBytes.mono inner, two.mono part⟩),
    step, gone, made, by have := s.here; x_fact, by have := s.there; x_fact,
    by dsimp only; rw [top, u4]; bv_omega, by dsimp only; rw [kept 5 (by decide), u5], forward⟩

end BtcLean.Impl.ISA.X86.Parse
