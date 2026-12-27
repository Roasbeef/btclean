import BtcLean.Impl.ISA.RV64.Parse.MadeRaw
import BtcLean.Impl.ISA.RV64.Parse.RefLayout
import BtcLean.Impl.ISA.RV64.Parse.TakeWhole
import BtcLean.Impl.ISA.RV64.Parse.TxTime
import BtcLean.Impl.ISA.RV64.Parse.WordRead

/-!
  # The return of Core's transaction reader on RV64

  Checked claims:
  * `txMake`: the function calls the constructor with the finished parts.
  * `txLeave`: the function stores the shared pointer and returns.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open CoreSha (Back)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d o : Word}
  {size c n most all : Nat} {ver time : UInt32} {tail rest : List UInt8} {xs : List SegwitInput}
  {ys : List TxOut} {tx : Tx} {m m0 heap out : Memory} {r u : Nat → Word}

/-- The constructor has returned to the reader. -/
structure TxBuilt (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (rest : List UInt8)
    (tx : Tx) (S : List (Word × Nat)) (heap : Memory) (t : State) : Prop where
  /-- The place in the code. -/
  at_ : t.pc = coreRV64ReadTxBase + 412#64
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H cell kind v t.mem
  /-- The saved registers. -/
  frame : ReaderFrame r v t.mem
  /-- The stream. -/
  feed : StreamAt p H a b size rest t.mem
  /-- What has changed. -/
  since : Since H [] S 0 heap t.mem
  /-- The parts have left the frame. -/
  gone : Cleared (r 2 - 176#64) t.mem
  /-- The finished transaction. -/
  made : Made H txLayout (H.taken m) (o + 56#64) tx t.mem
  /-- The address of the object. -/
  here : readLE t.mem (r 2 - 328#64) 8 = o
  /-- The address of the shared pointer. -/
  there : readLE t.mem (r 2 - 320#64) 8 = r 11
  /-- The stack pointer. -/
  u2 : t.regs 2 = r 2 - 368#64
  /-- The register that holds the address of the transaction. -/
  u19 : t.regs 19 = o + 56#64
  /-- The other registers. -/
  kept : Keeps [3, 4] t.regs r

set_option maxRecDepth 65536 in
/-- The call of the constructor. -/
theorem txMake (site : TxSite p r a b size) (owns0 : ReaderOwns H r a b (r 11) size 4992 16 m0)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m) (block : RowBlock H m0 o 184 m)
    (s : TxMid p lib H cell kind v r m a b size o ver c rest heap)
    (ins : Made H (vectorLayout fullLayout) (H.taken m) (r 2 - 176#64) xs heap)
    (outs : Made H (vectorLayout outputLayout) (H.taken m) (r 2 - 152#64) ys heap)
    (lock : readLE heap (r 2 - 276#64) 4 = time.toBitVec.setWidth 64)
    (fits : TxFits tx ver xs ys time) (short : (Codec.encode tx).length < 2 ^ 32)
    (u2 : u 2 = r 2 - 368#64) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 390#64, u, heap⟩
      (TxBuilt p lib H cell kind v r m a b size o rest tx
        [(o + 56#64, 128), (r 2 - 4992#64, 4992)] heap) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨_, _, _, _, _, arg, here, there, version⟩ := s
  have offStack := block.apart owns0.stack
  have offStream := block.apart owns0.stream
  have offBytes := block.apart owns0.bytes
  have low := s.since.owned owns.stack
  have code' := code .readTx
  rv_run code'
  refine leads_held (known := fun w out => (w 1 = coreRV64ReadTxBase + 412#64 ∧
    w 2 = r 2 - 368#64 ∧ w 10 = o + 56#64 ∧ w 11 = r 2 - 176#64 ∧ w 19 = o + 56#64 ∧
    Keeps [3, 4] w r) ∧ ParseHost p lib H cell kind v out ∧
    Changes [(r 2 - 124#64, 4)] heap out ∧
    readLE out (r 2 - 124#64) 4 = time.toBitVec.setWidth 64)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, env, by region,
      by rv_fact; exact signed_word _⟩
    fun w m1 ⟨⟨w1, w2, w10, w11, w19, kept⟩, env, stores, last⟩ => ?_
  have step := Since.changes (H := H) stores (by simpa using taken_part low (by region))
  have low1 := step.owned low
  have object1 := step.owned (s.since.owned block.taken)
  have mine (q : Word × Nat) (y : Word) (hit : Hits q y) (part : Part q (r 2 - 4992#64, 4992)) :
      H.taken m y := owns.stack.hit (r := (r 2 - 4992#64, 4992)) (part y hit)
  have head (b : Word) (part : Part (b, 24) (r 2 - 4992#64, 4992))
      (gap : Apart (r 2 - 124#64, 4) (b, 24)) : Copy heap m1 b b 24 :=
    step.copy (taken_part low part) (by simpa using gap)
  have ins1 := ins.since step (by simpa using fun y hit => mine _ y hit (by region))
    (.copy (head _ (by region) (by region)))
  have outs1 := outs.since step (by simpa using fun y hit => mine _ y hit (by region))
    (.copy (head _ (by region) (by region)))
  have raw : Made H rawLayout (H.taken m) (r 2 - 176#64) tx m1 := made_raw ins1
    (by rwa [show r 2 - 176#64 + 24#64 = r 2 - 152#64 by bv_omega])
    (by
      rw [show r 2 - 176#64 + 48#64 = r 2 - 128#64 by bv_omega]
      rv_fact)
    (by rwa [show r 2 - 176#64 + 52#64 = r 2 - 124#64 by bv_omega]) fits
  have ownObject := block.owned
  have inner : Part (o + 56#64, 128) (o, 184) := part_slice (o := 56) (by decide)
  have object : Owned p.readable p.writable 8 (o + 56#64, 128) := by region
  have offInner := offStack.mono inner
  have env' := env.hashing
  have ownInner := taken_part object1 inner
  have feed1 := s.feed.since step (by simpa using by region) (by simpa using by region)
  have frame1 := s.frame.copied (step.copy (taken_part low (by region)) (by simpa using by region))
  clear ins outs ins1 outs1 s head
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := env.host
  rv_call leads_takeTx (H := H) (far := H.taken m) (tx := tx) (cell := cell) env'
    (made := by rw [w11]; exact raw)
    (site := by
      constructor
      · rw [w1]; decide
      · rw [w2]; region
      · rw [w10]; exact object
      · rw [w11]; region
      · rw [w2, w10]; region
      · rw [w2, w11]; region
      · rw [w10, w11]; region)
    (mine := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      rw [w2, w10, w11]
      exact ⟨taken_part low1 (by region), ownInner, taken_part low1 (by region)⟩)
    (hidden := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      rw [w2, w10, w11]
      exact ⟨fun y hit => mine _ y hit (by region), fun y hit => block.taken.hit (inner y hit),
        fun y hit => mine _ y hit (by region)⟩) (short := short) with q m2 changes ⟨gone, made⟩
  unfold takeWrites at changes
  rw [w2, w10, w11] at changes
  rw [w11] at gone
  rw [w10] at made
  have stores2 : Changes [(o + 56#64, 128), (r 2 - 4992#64, 4992)] m1 m2 := by region
  have step2 := Since.changes (H := H) stores2 (by simpa using ⟨ownInner, low1⟩)
  have frame2 : ReaderFrame r v m2 := frame1.copied ((Since.changes (H := H) changes (by
    simpa using ⟨taken_part low1 (by region), taken_part ownInner (.head (by decide)),
      taken_part low1 (by region)⟩)).copy (taken_part low1 (by region)) (by
        simpa using ⟨by region, by region, by region⟩))
  refine .done ⟨rfl, env, frame2, feed1.since step2
      (by simpa using ⟨offStream.mono inner, one⟩) (by simpa using ⟨offBytes.mono inner, two⟩),
    (step.parts (by simpa using .inr (by region))).inside step2 (by simp [Covered, Part.refl]),
    gone, made, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The code behind the constructor. The two vectors are empty now, so there is
nothing to destroy, and the shared pointer of the caller was empty. -/
theorem txLeave (site : TxSite p r a b size) (owns0 : ReaderOwns H r a b (r 11) size 4992 16 m0)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m) (block : RowBlock H m0 o 184 m)
    (first : Since H [] [(a, 32), (r 2 - 4992#64, 4992)] 1 m0 m)
    (since : Since H [] [(a, 32), (r 2 - 4992#64, 4992)] c m heap)
    (empty : readLE m (r 11 + 8#64) 8 = 0#64) (t : State)
    (s : TxBuilt p lib H cell kind v r m a b size o rest tx
      [(o + 56#64, 128), (r 2 - 4992#64, 4992)] heap t) :
    Leads p lib t fun t => Back ⟨coreRV64ReadTxBase, r, m0⟩ t ∧
      Since H [] [(a, 32), (r 11, 16), (r 2 - 4992#64, 4992)] (1 + c) m0 t.mem ∧
      StreamAt p H a b size rest t.mem ∧ Made H refLayout (H.taken m0) (r 11) tx t.mem := by
  obtain ⟨pc, u, m2⟩ := t
  have ⟨at_, env, frame, feed, step, ⟨g1, g2, _, g3, g4, _⟩, made, here, there, u2, u19, kept⟩ := s
  dsimp only at at_ env frame feed step g1 g2 g3 g4 made here there u2 u19 kept
  subst at_
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := frame
  have ⟨_, value⟩ := known
  have offStack := block.apart owns0.stack
  have offResult := block.apart owns0.object
  have offStream := block.apart owns0.stream
  have offBytes := block.apart owns0.bytes
  have inner : Part (o + 56#64, 128) (o, 184) := part_slice (o := 56) (by decide)
  have clear' : readLE m2 (r 11 + 8#64) 8 = 0#64 := by
    have one := since.copy owns.object (by simpa using ⟨five.symm, three⟩)
    have two := step.copy (since.owned owns.object) (by simpa using ⟨offResult.mono inner, three⟩)
    clear made
    rv_fact
  have code' := code .readTx
  rv_run code'
  rv_run code'
  rv_run code'
  rv_run code'
  rv_run code'
  have own2 := step.owned (since.owned owns.object)
  refine leads_pause (known := fun out => ReaderFrame r v out ∧ ParseHost p lib H cell kind v out ∧
    Changes [(r 11, 16)] m2 out ∧ readLE out (r 11) 8 = o + 56#64)
    ⟨by constructor <;> rv_fact, env, by region, by rv_fact⟩
    fun m3 ⟨frame, env, stores, ptr⟩ => ?_
  have last := Since.changes (H := H) stores (by simpa using own2)
  have all : Since H [] [(a, 32), (r 11, 16), (r 2 - 4992#64, 4992)] (1 + c + 0 + 0) m0 m3 :=
    (((first.parts (by simp [Part.refl])).inside since (by simp [Covered, Part.refl])).trans step
      (by simp) (by
        simpa using ⟨.inr fun y hit => block.fresh y (inner y hit),
          .inl (by simp [Part.refl])⟩)).inside
      last (by simp [Covered, Part.refl])
  have object : Shown p.readable 8 (o + 56#64, 128) := by
    have := block.owned
    exact (show Owned p.readable p.writable 8 (o + 56#64, 128) by region).toShown
  have inUse : H.Owned m3 (o + 56#64) 128 :=
    last.owned (step.owned (since.owned (taken_part block.taken inner)))
  have ref : Made H refLayout (H.taken m0) (r 11) tx m3 := made_ref
    ((made.since last (by simpa using fun y hit => owns.object.hit (r := (r 11, 16)) hit)
      (.copy (last.copy (step.owned (since.owned (taken_part block.taken inner)))
        fun q mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact (offResult.mono inner).symm))).away
      fun y own => first.used y own (by simp [Outside]))
    ptr object inUse fun y hit => block.fresh y (inner y hit)
  have feed := feed.since last (by simpa using five) (by simpa using six)
  clear made
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := frame
  have ⟨_, value⟩ := known
  have code' := code .readTx
  rv_run code'
  rv_run code'
  exact .done
    ⟨⟨Symbolic.even_target _ link, by simp only [↓readPut], show Keeps CoreSha.saved _ r by
    dsimp only; rv_keeps⟩, all, feed, ref⟩

end BtcLean.Impl.ISA.RV64.Parse
