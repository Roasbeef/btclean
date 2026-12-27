import BtcLean.Impl.ISA.RV64.CoreEvalInserted
import BtcLean.Impl.ISA.RV64.CoreEvalMiddleMove

/-!
  # A call that inserts at any place of a full stack on RV64

  Checked claims:
  * `middleLeave`: the function stores the new header of the stack and
    returns with the registers of its caller.
  * `middleCode`: the function has all parts of an insertion.
  * `Loaded.middleCall`: a call with a vector of a handler inserts a copy of
    the vector. At most two requests for storage are used.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m m0 : Memory} {cell sp old out vec item t back slot guard ptr array a : Word}
  {E : EvalCall} {mine : List (Word × Nat)} {i k n n' len room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare} {g r : Nat → Word}
  {u : State} {post : State → Prop}

/-- The three pointers of the stack are stored. The epilogue checks the
guard and restores the caller's registers. -/
theorem middleLeave (linked : Linked p m) (room : Room p 4096 112 0 sp) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = middleFreed g out vec cell item i n len array a j)
    (write : Span p.writable vec 24) (even : vec.toNat % 8 = 0)
    (away : Apart (growRange sp) (vec, 24))
    (tls : DataAccess p.readable cell 8) (canary : readLE m cell 8 = guard)
    (gap : Apart (vec, 24) (cell, 8))
    (words : Slots m sp (growSaved g guard back)) (evenBack : back.toNat % 2 = 0) :
    CheckedArrives p ⟨growEntry + 356, r, m⟩ (fun t => CallSite (sp + 112#64) g back t ∧
      Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = array + word (24 * (n + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown n)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨w0, w8, w16⟩ := rowFields write even
  rw [saved_all] at kept
  simp only [middleFreed, middleStored, middleFilled, middleInner, middleOuter, put_apply,
    Nat.reduceEqDiff, ↓reduceIte] at kept
  obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  generalize array + word (24 * (n + 1)) = place at *
  rv_steps 3 linked ex room [top, r9, r19, r20, r21, r23, tripled (grown n)]
  have built : Changes [(vec, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64)
      (word (24 * grown n) + array)) vec array) (vec + 8#64) place) := by rv_fields
  have one : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64)
      (word (24 * grown n) + array)) vec array) (vec + 8#64) place) vec 8 = array := by
    rv_norm [r20]
  have two : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64)
      (word (24 * grown n) + array)) vec array) (vec + 8#64) place) (vec + 8#64) 8 = place := by
    rv_norm [r20]
  have three : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64)
      (word (24 * grown n) + array)) vec array) (vec + 8#64) place) (vec + 16#64) 8 =
        array + word (24 * grown n) := by
    rv_norm [r20]
    exact BitVec.add_comm _ _
  generalize storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64) (word (24 * grown n) + array)) vec
    array) (vec + 8#64) place = heap at *
  have canary' := (built.read (Clear.apart (r := (cell, 8))
    (List.forall_mem_singleton.mpr gap))).trans canary
  have words' := words.changes built (lo := 8#64) (n := 104) (Clear.apart (r := (sp + 8#64, 104))
    (List.forall_mem_singleton.mpr (away.symm.mono_right (growRange_slot _ _ (by decide)))))
    (by simp [growSaved])
  simp only [Slots, growSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at words'
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, -⟩ := words'
  rv_steps 2 linked ex room [top, r21, canary', w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12,
    w13, bne, BitVec.xor_self, beq_self_eq_true]
  exact ⟨_, .refl, ⟨even_link evenBack, rfl, by simp [saved, put_apply, r3, r4, r27]⟩, built, one,
    two, three⟩

/-- The addresses and registers of the function. -/
def middlePlan (out vec cell item guard back : Word) (g : Nat → Word) (i n len : Nat) :
    InsertPlan where
  outerBack := growEntry + 446
  itemBack := growEntry + 152
  filled := growEntry + 196
  freed := growEntry + 356
  outerRegs := middleOuter g out vec cell item i n
  itemRegs := middleInner g out vec cell item i n len
  filledRegs := middleFilled g out vec cell item i n len
  freedRegs := middleFreed g out vec cell item i n len
  vals := growSaved g guard back

/-- The facts about the memory that the code needs. -/
def MiddleReady (p : Permissions) (m : Memory) : Prop :=
  Linked p m ∧ readLE m spanAt 8 = spanThird

/-- The function has all parts of an insertion. -/
theorem middleCode (fixed : EvalFixed p H lib S base start cell E) (le : i ≤ n)
    (small : n ≤ 4000256)
    (short : len ≤ 520) (even : back.toNat % 2 = 0) :
    InsertCode p (MiddleReady p)
      (middlePlan out E.vec cell item guard back g i n len) cell (E.sp - 112#64) E.vec
      out item ptr guard back g i n len where
  request := fun ready top kept block write even access evenItem first last => by
    refine middleItem ready.1 top kept block write even access evenItem first last short |>.imp
      fun t done => ⟨done.1, done.2.1, ?_⟩
    by_cases none : len = 0
    · subst none
      exact done.2.2
    · have := done.2.2
      rw [ite_eq_right none] at this ⊢
      exact this
  copy := fun ready top kept block write even access evenItem first last pos from_ into =>
    middlePlace ready.1 top kept block write even access evenItem first last pos short from_ into
  move := fun code top kept evenA evenO evenV fill read apart null access gap stop =>
    middleMove code fixed.span.read top kept le small evenA evenO evenV fill read apart null
      access gap stop
  leave := fun ready top kept saves canary write evenV apart =>
    middleLeave ready.1 ((fixed.frame.callee (BitVec.sub_add_cancel _ _).symm (by decide)
      (by decide) (by decide)).room fixed.ses) top kept write evenV apart fixed.ses.tls canary
      (fixed.ses.away.mono fixed.inside) saves even
  even := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [middlePlan] <;> decide
  fits := by simp [middlePlan, growSaved]

/-- A call inserts a copy of one of the vectors into a full stack. -/
theorem Loaded.middleCall (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1 + units (24 * grown rows.length)) u.mem n old room
      last out cap rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520) (full : rows.length = cap)
    (few : rows.length ≤ 4000256) (le : i ≤ rows.length)
    (call : Calling E.sp g m0 growEntry back u) (even : back.toNat % 2 = 0)
    (dst : u.regs 10 = E.vec) (pos : u.regs 11 = out + word (24 * i))
    (src : u.regs 12 = E.sp + slot)
    (next : ∀ v out' cap' a, CallSite E.sp g back v →
      Loaded H S base start E mine k v.mem n old room last out' cap'
        (insertRow rows i ⟨a, bytes.length, bytes⟩) vs [] → Served p lib post v) :
    Served p lib post u := by
  have eq : E.sp - 112#64 + 112#64 = E.sp := BitVec.sub_add_cancel _ _
  have frame : StackFrame S 4096 112 (E.sp - 112#64) :=
    fixed.frame.callee eq.symm (by decide) (by decide) (by decide)
  have frameLow : Part (growRange (E.sp - 112#64)) E.range := by
    have := E.slots (os := growSlots) (by decide)
    rw [growSlots_spots] at this
    exact this _ (List.mem_singleton_self _)
  have away {a v : Word} (word : StaticWord p H S base a 8 v) :
      DisjointRead (E.sp - 112#64 - BitVec.ofNat 64 4096) (4096 + 112) a 8 :=
    (word.away.mono frame.inside).reads
  have read : Span p.readable E.vec 24 := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  refine h.insert fixed mem short (Code := MiddleReady p) (P := middlePlan out E.vec cell
      (E.sp + slot) (readLE base cell 8) back u.regs i rows.length bytes.length)
    (fun work => ⟨fixed.linked.work fixed.ses work, fixed.span.now work⟩)
    (middleCode fixed le few short even) full few le ?_ fun v out' cap' a site rest =>
      next v out' cap' a ⟨site.pc, site.top, fun j own => (site.kept j own).trans
        (call.kept j own)⟩ rest
  obtain ⟨t, path, done⟩ := middleEnter (m := u.mem) (r := u.regs)
    (fixed.linked.work fixed.ses h.stage.work) (frame.room fixed.ses) (call.top.trans eq.symm)
    call.link (frame.seen fixed.ses h.stage.work) dst pos src read fixed.vecEven
    ((fixed.apart.mono frameLow).mono_right (Part.head (k := 16) (by decide))).reads
    h.stage.stack.first h.stage.stack.last few le (fixed.third.now h.stage.work) fixed.third.read
    (away fixed.third) (fixed.most.now h.stage.work) fixed.most.read (away fixed.most)
  have entry : (⟨growEntry + 0, u.regs, u.mem⟩ : State) = u := by
    rw [show growEntry + 0 = u.pc from (BitVec.add_zero _).trans call.pc.symm]
  rw [entry] at path
  exact ⟨t, path, done⟩

end BtcLean.Impl.ISA.RV64.CoreEval
