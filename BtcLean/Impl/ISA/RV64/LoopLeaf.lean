import BtcLean.Impl.ISA.LoopLink
import BtcLean.Impl.ISA.LoopStackPart
import BtcLean.Impl.ISA.RV64.LoopDispatch
import BtcLean.Impl.ISA.RV64.LoopOpcode

/-!
  # The opcode blocks of btcd's RV64 dispatcher that call one function

  Such a block moves the arguments into their registers, calls the function of
  the opcode, restores the link and returns. The dispatcher then meets the
  contract of the opcode if the function meets it.

  Checked claims:
  * A proof for the main stack is a proof for the whole state of the loop.
  * The result of a function below the dispatcher is the result of the
    dispatcher.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (Context Opcode ScriptError)
open BtcLean.Script.Interpreter (execute)

/-- The function at `base` does what the Script rule says for the opcode `op`,
and `err` finds the type word of its error. -/
def Leaves (j : Job) (lib : Library) (base : Word) (args : Args) (op : UInt8)
    (err : (Nat → Word) → Word) : Prop :=
  ∀ (v : Visit) (s : State), v.op = op → Entered j v base args s →
    Served j.p lib (fun t => Back s t ∧
      After j v s.mem (opcodeRule j.ctx op v.data.bytes v.next v.st) (err t.regs) t.mem) s

/-- The registers at the block of an opcode, in terms of the arguments of the
dispatcher. -/
def Landed (op : UInt8) (vm : Word) (data : Item) (r : Nat → Word) : Prop :=
  ∃ q, dispatchArgs vm (record btcdRV64OpcodesBase op) data q ∧ ∀ k ≠ 2, r k = settled op q k

variable {j : Job} {lib : Library} {op : UInt8} {off back : Nat} {fn : Word} {args : Args}
  {err : (Nat → Word) → Word}

/-- The rule of an opcode, given by its rule on the main stack. -/
def OnStack (ctx : Context) (op : UInt8)
    (rule : List UInt8 → List (List UInt8) → Except ScriptError (List (List UInt8))) : Prop :=
  (Opcode.ofByte op).isConditional = false ∧ ∀ data next st, execute ctx data next
    (Opcode.ofByte op) st = (rule data st.stack).map fun s => { st with stack := s }

/-- A proof for the main stack is a proof for the whole state of the loop. -/
theorem StackRuns.runs {base : Word}
    {rule : List UInt8 → List (List UInt8) → Except ScriptError (List (List UInt8))}
    (h : StackRuns j lib base args op rule) (same : OnStack j.ctx op rule) :
    Runs j lib base args op := by
  rintro v s rfl entered
  refine (h v s rfl entered).mono fun t ⟨back, done⟩ => ⟨back, ?_⟩
  rw [(entered.given.executed same.1).2, same.2]
  exact done.after entered.given

/-- A block that calls one function and returns after it. -/
theorem dispatch_call (known : ∀ I m, j.extra I m → Dispatches j.p I m) (at_ : leaf op = off)
    (link : btcdRV64DispatchOpcodeBase + word back &&& ~~~1 =
      btcdRV64DispatchOpcodeBase + word back)
    (go : ∀ (data : Item) (r : Nat → Word) (m : Memory),
      Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m →
      TextAccess j.p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size →
      Span j.p.readable j.pl.vm 440 → Landed op j.pl.vm data r →
      CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
        t.pc = fn ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + word back ∧ t.regs 2 = r 2 ∧
          t.regs 27 = r 27 ∧ args j.pl.vm (record btcdRV64OpcodesBase op) data t.regs ∧ t.mem = m)
    (leave : ∀ (r : Nat → Word) (m : Memory),
      Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m →
      TextAccess j.p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size →
      DataAccess j.p.readable (r 2) 8 →
      CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word back, r, m⟩ fun t =>
        t.pc = readLE m (r 2) 8 &&& ~~~1 ∧ t.regs 2 = r 2 + 104 ∧ t.regs 27 = r 27 ∧
          t.regs 10 = err r ∧ t.mem = m)
    (run : Leaves j lib fn args op err) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  rintro v ⟨_, r, m⟩ rfl ⟨rfl, ret, stack, thread, ⟨vm, rec, ptr, len, cap⟩, given⟩
  dsimp only at ret stack thread vm rec ptr len cap given ⊢
  have deep : j.need + 104 ≤ v.a.depth := given.area.1
  have top := given.area.2
  have f := given.frame
  have code := known _ _ given.extra
  refine .block (dispatch_start f (by omega) (by omega) code stack thread rec)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, regs1, mem1⟩ => ?_
  dsimp only at pc1 sp1 regs1 mem1
  subst pc1
  have writes : Changes [(v.a.sp - word 104, 104), slots v.a.sp] m m1 := by
    rw [mem1]
    exact saved_writes _ _ _
  have same := area_writes f.held (by omega) (by omega) writes
  have lower := given.lower same rfl
  have code1 := (known _ _ lower.extra).code
  have engine := given.holds.engine.read
  have keep : readLE m1 (v.a.sp - word 104) 8 = r 1 := by
    rw [mem1]
    have := Segwit.puts_new (m := m) (sp := v.a.sp - word 104) (off := 0) (v := r 1)
      (l := [(0, 8, r 1), (0, 8, r 1), (128, 8, r 12)]) rfl
    rwa [show v.a.sp - word 104 + word 0 = v.a.sp - word 104 from BitVec.add_zero _] at this
  rw [at_]
  refine .block (go v.data r1 m1 code1.2.2 code1.1 engine
    ⟨r, ⟨vm, rec, ptr, len, cap⟩, regs1⟩) fun ⟨_, r2, m2⟩ ⟨pc2, back2, sp2, g2, args2, mem2⟩ => ?_
  dsimp only at pc2 back2 sp2 g2 args2 mem2
  subst pc2 mem2
  have g1 : r1 27 = v.g :=
    (regs1 27 (by decide)).trans ((settled_far (.inr (by decide))).trans thread)
  refine (run (v.lower 104) ⟨_, r2, m2⟩ rfl {
    pc := rfl
    even := by dsimp only; rw [back2, link]
    stack := sp2.trans sp1
    thread := g2.trans g1
    args := args2
    given := lower }).bind fun ⟨_, r3, m3⟩ ⟨⟨pc3, sp3, g3⟩, done⟩ => ?_
  dsimp only at pc3 sp3 g3 done
  have link3 := (After.link lower done).trans keep
  have all := After.raise given (by decide) writes done
  rw [back2] at pc3
  subst pc3
  have extra3 := j.steady _ _ _ m3 lower.extra fun x mem =>
    ⟨mem, (lower.holds.inputs (J := v.I) lower.frame lower.area.2.ge done.1 x mem).2⟩
  have code3 := (known _ _ extra3).code
  have low : (v.a.sp - word 104).toNat % 8 = 0 := lower.frame.aligned
  have slot : DataAccess j.p.readable (r3 2) 8 := by
    rw [sp3, sp2, sp1]
    have := lower.frame.load (off := 0) (by rw [lower.area.2]; decide) rfl
    rwa [show (v.lower 104).a.sp + word 0 = v.a.sp - word 104 from BitVec.add_zero _] at this
  refine Served.block (leave r3 m3 code3.2.2 code3.1 slot)
    fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, res, mem4⟩ => .done ?_
  dsimp only at pc4 sp4 g4 res mem4
  subst mem4
  refine ⟨⟨?_, ?_, ?_⟩, by dsimp only; rw [res]; exact all⟩
  · dsimp only
    rw [pc4, sp3, sp2, sp1]
    exact (congrArg (· &&& ~~~1) link3).trans ret
  · dsimp only
    rw [sp4, sp3, sp2, sp1, stack]
    exact BitVec.sub_add_cancel _ _
  · dsimp only
    rw [g4, g3, g2, g1, thread]

end BtcLean.Impl.ISA.RV64.Loop
