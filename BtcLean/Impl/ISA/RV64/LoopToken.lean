import BtcLean.Impl.ISA.LoopFetch
import BtcLean.Impl.ISA.LoopTable
import BtcLean.Impl.ISA.RV64.LoopFail
import BtcLean.Impl.ISA.RV64.LoopPush
import BtcLean.Impl.ISA.RV64.NextSuccessAccess
import BtcLean.Impl.ISA.RV64.OpCheckSigPops

/-!
  # The tokenizer call of btcd's Step on RV64

  Step calls the tokenizer in the middle of a run of the script. The state of the
  loop has everything that the proof of the tokenizer needs: the linked code
  and the opcode tables are inputs, and the tokenizer record is an object that
  only Step and the tokenizer write.

  Checked claims:
  * In every state between two opcodes the call meets the contract of the
    tokenizer.
  * The tokenizer changes only its record, its frame and one argument slot.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (Input OutsideTables Published SliceHeader StackSlot record word)
open BtcLean.Script (Context Token)

set_option maxRecDepth 100000

/-- What Step needs from the linked image to read an opcode. -/
structure StepCode (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- Step. -/
  step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep)
  /-- The tokenizer. -/
  next : Linked p I m (btcdRV64NextBase, btcdRV64Next)
  /-- The opcode table. -/
  table : OpTable p I btcdRV64OpcodesBase m
  /-- The pointer to the table. -/
  slot : DataAccess p.readable btcdRV64Slot 8 ∧ Span I btcdRV64Slot 8 ∧
    readLE m btcdRV64Slot 8 = btcdRV64OpcodesBase
  /-- The table of the OP_SUCCESS opcodes. -/
  success : Span I btcdRV64SuccessBase 256 ∧ ∀ op : UInt8,
    m (btcdRV64SuccessBase + op.toBitVec.zeroExtend 64) = if Script.isOpSuccess op then 1 else 0
  /-- The write barrier is off. -/
  barrier : BarrierOff p I m

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g base link : Word} {I : Word → Prop}
  {ctx : Context} {pl : Place} {pos : Nat} {m heap : Memory} {r : Nat → Word} {t : Token}
  {rest : List UInt8}

/-- The whole opcode table is an input. -/
theorem table_whole (h : OpTable p I btcdRV64OpcodesBase m) :
    Span I btcdRV64OpcodesBase (256 * 32) := by
  have at_ (i : Nat) (lt : i < 256) :
      record btcdRV64OpcodesBase (UInt8.ofNat i) = btcdRV64OpcodesBase + word (32 * i) := by
    rw [record, word]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, UInt8.toBitVec_ofNat', BitVec.toNat_setWidth,
      show (32 : Word).toNat = 32 from rfl]
    omega
  refine ⟨by decide, fun i lt => ?_⟩
  have := (h.fixed (UInt8.ofNat (i / 32))).2 (i % 32) (Nat.mod_lt _ (by decide))
  rwa [at_ _ (by omega), BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- The frame of the tokenizer. -/
theorem next_frame (sp : Word) (k : Nat) : Next.frame sp + word k = sp - word 104 + word k := by
  rw [Next.frame, BitVec.sub_eq_add_neg]
  rfl

/-- The call of the tokenizer meets its contract. -/
theorem StepCode.access (c : StepCode p I m) (f : GoFrame p H a g I m m) (deep : 104 ≤ a.depth)
    (top : 16 ≤ a.top) (e : Engine p I ctx pl m) (own : GoOwned p H a I (pl.vm + 176) 112 m)
    (token : TokenAt pl.vm pl.text ctx.script.length pl.cap pos m)
    (lt : pos < ctx.script.length) (stack : r 2 = a.sp) (self : r 10 = pl.vm + 176)
    (thread : r 27 = g) (even : r 1 &&& ~~~1 = r 1) :
    Next.PushAccess p r m pl.text ctx.script pos pl.cap lt := by
  have low := f.callee (k := 104) (d := a.depth - 104) (top := 104 + a.top) (by omega) (by omega)
    rfl
  have mine := own.callee (k := 104) (d := a.depth - 104) (top := 104 + a.top) f (by omega)
    (by omega)
  have base0 : Next.frame (r 2) = (a.callee 104 (a.depth - 104) (104 + a.top)).sp + word 0 := by
    rw [stack]
    exact (BitVec.add_zero _).symm.trans (next_frame a.sp 0)
  have base1 : Next.frame (r 2) + 112 =
      (a.callee 104 (a.depth - 104) (104 + a.top)).sp + word 112 := by
    rw [stack]
    exact next_frame a.sp 112
  have away {b : Word} {n : Nat} (s : Span I b n) :
      DisjointRead (Next.frame (r 2)) 8 b n ∧ DisjointRead (Next.frame (r 2) + 112) 8 b n ∧
        DisjointRead (pl.vm + 176) 88 b n := by
    rw [base1, base0]
    exact ⟨low.apart s (off := 0) (by change 0 + 8 ≤ 104 + a.top; omega),
      low.apart s (off := 112) (by change 112 + 8 ≤ 104 + a.top; omega),
      fun i hi => Nat.le_trans (by decide) (own.apart _ (s.2 i hi))⟩
  have code : Span I pl.text ctx.script.length := e.code.1.mono fun _ s => s.2
  have tables (x : Word) (n : Nat)
      (sel : ∀ {b : Word} {k : Nat}, Span I b k → DisjointRead x n b k) :
      OutsideTables x n pl.text ctx.script.length btcdRV64Slot btcdRV64OpcodesBase
        btcdRV64SuccessBase :=
    ⟨sel code, sel c.slot.2.1, sel (table_whole c.table), sel c.success.1⟩
  have tokAway (off : Nat) (fits : off + 8 ≤ 104 + a.top) :
      DisjointRead ((a.callee 104 (a.depth - 104) (104 + a.top)).sp + word off) 8
        (pl.vm + 176) 88 :=
    fun i hi => mine.frame low (off := off) (l := 8) fits i (by omega)
  have short := e.size
  exact {
    bound := short.2.2
    fits := short.1
    limit := short.2.1
    entry := by
      refine ⟨c.next.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [thread]
        exact ⟨f.guard.1, f.guard.2.1⟩
      · rw [base0]
        exact low.store (off := 0) (by change 0 + 8 ≤ 104 + a.top; omega) rfl
      · rw [base0]
        exact low.load (off := 0) (by change 0 + 8 ≤ 104 + a.top; omega) rfl
      · rw [self]
        exact e.read.field 176 88 (by decide)
      · rw [self]
        exact (Spend.rvSlot (n := 8) e.read e.lined.1 (by decide) (by decide) (by decide)).1
    lookup := by
      refine ⟨c.slot.1, ⟨?_, ?_⟩, e.code.1.mono fun _ s => s.1, ?_⟩
      · exact Nat.mod_one _
      · have := (c.table.read 0).field 0 1 (by decide)
        exact this
      · exact Spend.rvSlot (c.table.read _) (record_lined c.table.lined) (by decide) (by decide)
          (by decide)
    write := by rw [self]; exact e.write.field 176 88 (by decide)
    save := by
      rw [base1]
      exact low.store (off := 112) (by change 112 + 8 ≤ 104 + a.top; omega) rfl
    barrier := c.barrier.1
    mapped := c.next.2.2
    stack := by
      rw [thread, stack]
      have := f.bound
      omega
    aligned := even
    input := by
      rw [self]
      have plus (off add : Nat) : pl.vm + BitVec.ofNat 64 off + BitVec.ofNat 64 add =
          pl.vm + BitVec.ofNat 64 (off + add) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      obtain ⟨one, two, three, four, five⟩ := token
      refine ⟨⟨one, ?_, ?_, e.code.2⟩, ⟨c.slot.2.2, fun op => ⟨c.table.value op, c.table.width op,
        c.success.2 op⟩⟩, ?_, ?_, c.barrier.2.2⟩
      · exact (congrArg (readLE m · 8) (plus 176 8)).trans two
      · have : readLE m (pl.vm + 176 + 28) 4 = word pos :=
          (congrArg (readLE m · 4) (plus 176 28)).trans four
        rw [this, Tokenizer.signed32, word, BitVec.truncate,
          BitVec.setWidth_ofNat_of_le (by decide), BitVec.toInt_ofNat',
          Int.bmod_eq_of_le (by omega) (by omega)]
      · exact (congrArg (readLE m · 8) (plus 176 16)).trans three
      · exact (congrArg (readLE m · 8) (plus 176 72)).trans five
    link := by
      rw [self]
      refine ⟨?_, tables _ _ fun s => (away s).1, (away c.barrier.2.1).1⟩
      rw [base0]
      exact tokAway 0 (by omega)
    spill := by
      rw [self]
      refine ⟨?_, tables _ _ fun s => (away s).2.1, (away c.barrier.2.1).2.1⟩
      rw [base1]
      exact tokAway 112 (by omega)
    safe := by rw [self]; exact tables _ _ fun s => (away s).2.2
    flag := by rw [self]; exact (away c.barrier.2.1).2.2
    code := (away c.next.2.1).1
    text := by rw [self]; exact (away c.next.2.1).2.2 }

/-- The words that the tokenizer changes: its link, the argument slot of its
caller and the tokenizer record. -/
def tokenWords (sp vm : Word) : List (Word × Nat) :=
  [(sp - word 104, 8), (sp + word 8, 8), (vm + 176, 88)]

/-- Before the end of the script the tokenizer returns true. It publishes the
opcode of the reference and its pushed bytes. -/
theorem StepCode.finds (c : StepCode p I m) (f : GoFrame p H a g I m m) (deep : 104 ≤ a.depth)
    (top : 16 ≤ a.top) (e : Engine p I ctx pl m) (own : GoOwned p H a I (pl.vm + 176) 112 m)
    (token : TokenAt pl.vm pl.text ctx.script.length pl.cap pos m)
    (lt : pos < ctx.script.length)
    (read : Token.read ctx.script[pos] (ctx.script.drop (pos + 1)) = some (t, rest))
    (stack : r 2 = a.sp) (self : r 10 = pl.vm + 176) (thread : r 27 = g)
    (even : r 1 &&& ~~~1 = r 1) :
    CheckedArrives p ⟨btcdRV64NextBase, r, m⟩ fun s =>
      s.pc = r 1 ∧ s.regs 2 = a.sp ∧ s.regs 27 = g ∧ s.regs 10 = 1 ∧
        Changes (tokenWords a.sp pl.vm) m s.mem ∧
        Published m s.mem (pl.vm + 176) pl.text btcdRV64Slot btcdRV64OpcodesBase
          btcdRV64SuccessBase btcdRV64Barrier ctx.script pos pl.cap t rest ∧
        SliceHeader s.mem (pl.vm + 176) pl.text pos pl.cap t := by
  obtain ⟨u, path, pc, _, sp, thread', yes, kept, _, done, slice⟩ := OpCheckSig.returns_arrive
    (Next.checked_readSlice (c.access f deep top e own token lt stack self thread even) read)
  rw [self] at done slice
  refine ⟨u, path, pc, sp.trans stack, thread'.trans thread, yes, fun x away => ?_, done, slice⟩
  have one {b : Word} {n : Nat} (far : n ≤ (x - b).toNat) : DisjointRead b n x 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rwa [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _]
  have same := kept x 1 (by rw [self]; exact one (away (pl.vm + 176, 88) (by simp [tokenWords])))
    (by
      rw [stack, show Next.frame a.sp = a.sp - word 104 from
        (BitVec.sub_eq_add_neg _ _).symm]
      exact one (away (a.sp - word 104, 8) (by simp [tokenWords])))
    (by
      rw [stack, show Next.frame a.sp + 112 = a.sp + word 8 by
        rw [Next.frame, BitVec.add_assoc]
        rfl]
      exact one (away (a.sp + word 8, 8) (by simp [tokenWords])))
  simpa [readLE] using congrArg (BitVec.setWidth 8) same

end BtcLean.Impl.ISA.RV64.Loop
