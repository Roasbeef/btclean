import BtcLean.Impl.ISA.RV64.BuildWitnessRedeemReturn

/-!
  # The three witness errors of btcd's buildWitnessProgram on RV64

  The witness rule refuses a spend in three cases that buildWitnessProgram finds. In
  each case the function builds an error of three words on its stack, and the runtime
  copies it. The copy goes to NewEngine.

  Checked claims:
  * For each error the function asks the runtime for a copy of its three words.
  * After the copy, the function returns the error interface and the pointer to the
    copy.
  * The return keeps the caller's state and all live bytes outside the stack area of the
    function.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (errorType)

set_option maxRecDepth 32768

/-- Why buildWitnessProgram refuses a spend. -/
inductive Refusal where
  /-- There is a witness, but no script is a witness program. -/
  | unexpected
  /-- The locking script is a witness program, and the input script is not empty. -/
  | malleated
  /-- The redeem script is a witness program, and the input script is not its canonical
  push. -/
  | wrapped

namespace Refusal

/-- btcd's number of the error. -/
def code : Refusal → Word
  | unexpected => 63
  | malleated => 53
  | wrapped => 54

/-- The linked address of the message. -/
def text : Refusal → Word
  | unexpected => 0x5aa906
  | malleated => 0x5b8041
  | wrapped => 0x5b79be

/-- The length of the message. -/
def size : Refusal → Word
  | unexpected => 40
  | malleated => 58
  | wrapped => 57

/-- Where the function starts to build the error, as an offset in the function. -/
def start : Refusal → Word
  | unexpected => 418
  | malleated => 116
  | wrapped => 344

/-- Where the runtime returns to, as an offset in the function. -/
def back : Refusal → Word
  | unexpected => 454
  | malleated => 152
  | wrapped => 380

end Refusal

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp ra g old b : Word} {n : Nat}
  {s t start : State} {live : Word → Prop} {respond : State → Option State} {k : Refusal}

/-- The request to copy the error `k`. The two return addresses are still in the stack. -/
def Requests (k : Refusal) (m : Memory) (sp g : Word) (s : State) : Prop :=
  s.pc = btcdRV64ConvTBase ∧ s.regs 1 = btcdRV64BuildWitnessProgramBase + k.back ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 10 = errorType btcdRV64ErrorITab ∧
  s.regs 11 = sp + 64 ∧ Framed m s.mem sp 153 ∧ readLE s.mem sp 8 = readLE m sp 8 ∧
  readLE s.mem (sp + 88) 8 = readLE m (sp + 88) 8 ∧
  Spend.ErrorAt s.mem (sp + 64) k.code k.text k.size

/-- The function builds the error on its stack and asks the runtime for a copy. -/
theorem requests (k : Refusal)
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 153) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + k.start, r, m⟩
      (Requests k m sp (r 27)) := by
  have safe := FinalData.textAway write ex.2
  have jumpSafe := FinalData.textAway write jumpEx.2
  have initial : Framed m m sp 153 := fun _ _ _ => rfl
  cases k
  all_goals
    dsimp only [Refusal.start]
    rv_block mapped
    iterate 3
      simp (config := { failIfUnchanged := false }) only [stack, store64]
      refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
      rv_witness_store mapped safe
    rename_i final done
    have linked := done.mapped jumpSafe jump
    change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
    rv_block linked
    refine ⟨_, .refl, rfl, rfl, stack, rfl, rfl, ?_, done, ?_⟩
    · simp [put_apply, stack]
    dsimp only
    have atBase (out : Memory) : readLE out sp 8 = readLE out (sp + 0) 8 := by simp
    rw [atBase, atBase m]
    simp (disch := decide) only [Spend.ErrorAt, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
      BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight, true_and]
    decide

/-- After the answer of the runtime, the function returns the pointer to the copy. -/
theorem leaveRefused (k : Refusal)
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (stack : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64BuildWitnessProgramBase + k.back, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 = r 10) := by
  have ex₁ : Need (some p)
      (fun p => TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size) :=
    Need.some.mpr ex
  cases k
  all_goals
    dsimp only [Refusal.back]
    rv_block mapped
    rw [stack, saved]
    exact ⟨link, even, rfl, trivial⟩

/-- The run from `s` to the request for the copy of the error `k`, with the answer `t` of
the runtime. The function runs in the frame below `old`. -/
def ViaRefusal (k : Refusal) (p : Permissions) (respond : State → Option State) (old : Word)
    (s t : State) : Prop :=
  ∃ call, CheckedTrace p s call ∧ call.pc = btcdRV64ConvTBase ∧
    Mapped btcdRV64ConvTBase btcdRV64ConvT call.mem ∧
    TextAccess p btcdRV64ConvTBase btcdRV64ConvT.size ∧
    call.regs 1 = btcdRV64BuildWitnessProgramBase + k.back ∧ call.regs 2 = frame old ∧
    call.regs 10 = errorType btcdRV64ErrorITab ∧ call.regs 11 = frame old + 64 ∧
    Span p.readable (call.regs 11) 24 ∧
    Spend.ErrorAt call.mem (call.regs 11) k.code k.text k.size ∧ respond call = some t

/-- The function returns to its caller with the error table and a pointer to a copy of
the error `k`. Its stack area has `n` bytes at `b`. -/
def Refused (k : Refusal) (live : Word → Prop) (old b : Word) (n : Nat) (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ t.regs 2 = old ∧ t.regs 27 = s.regs 27 ∧
  t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧ DisjointRead old 296 (t.regs 11) 24 ∧
  Spend.ErrorAt t.mem (t.regs 11) k.code k.text k.size ∧
  readLE t.mem old 8 = readLE s.mem old 8 ∧ Preserved live b n s.mem t.mem

/-- The function has found the reason `k` to refuse the spend. It asks for a copy of the
error, the runtime answers, and the function returns the copy to its caller. So far the
function has changed only the area of `n` bytes at `b`. -/
theorem finishes {u : State} (at_ : u.pc = btcdRV64BuildWitnessProgramBase + k.start)
    (top : u.regs 2 = frame old) (thread : u.regs 27 = s.regs 27)
    (run : CheckedTrace p start u) (env : Setup p live old m) (image : Image p live s.mem old)
    (runtime : Runtime p respond (protect live old) start)
    (read : Span p.readable (frame old) 153) (write : Span p.writable (frame old) 153)
    (aligned : (frame old).toNat % 8 = 0) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (link : readLE u.mem (frame old) 8 = s.regs 1)
    (older : readLE u.mem old 8 = readLE s.mem old 8) (framed : Preserved live b n s.mem u.mem)
    (free : ∀ a j, Span live a j → DisjointRead old 296 a j → DisjointRead b n a j)
    (inside : ∀ a j, DisjointRead b n a j → DisjointRead (frame old) 153 a j) :
    ∃ t, ViaRefusal k p respond old start t ∧ Returns p t (Refused k live old b n s) := by
  obtain ⟨_, rs, heap⟩ := u
  dsimp only at at_ top thread link older framed
  subst at_
  have near {base : Word} {code : Array (BitVec 8)} {access : Prop}
      (h : Loaded live old s.mem base code access) :
      Mapped base code heap ∧ DisjointRead (frame old) 153 base code.size :=
    have gap := free _ _ h.2.2.1 h.2.2.2
    ⟨framed.mapped h.2.2.1 gap h.1, inside _ _ gap⟩
  have build := near image.build
  have box := near image.box
  have table := near image.table
  obtain ⟨call, path, pc, back, top', thread', ty, arg, localFrame, link', older', fields⟩ :=
    requests k build.1 image.build.2.1 (near image.jump).1 image.jump.2.1 write aligned top
  have mapped := localFrame.mapped box.2 box.1
  have args : Span p.readable (call.regs 11) 24 := by
    rw [arg]
    exact read.field 64 24 (by decide)
  have trace := run.trans path
  obtain ⟨⟨_, regs, result⟩, response, ⟨ret, spEq, tls, preserve⟩, copy⟩ :=
    runtime call trace pc mapped ty args
  dsimp only at ret spEq tls preserve copy
  rw [← arg] at fields
  refine ⟨_, ⟨call, trace, pc, mapped, image.box.2.1, back, top', ty, arg, args, fields,
    response⟩, ?_⟩
  rw [back] at ret
  subst ret
  rw [top'] at spEq copy
  have liveLink : Span (protect live old) (frame old) 8 :=
    ⟨by have := read.1; omega, fun i hi => .inr ⟨i, hi, rfl⟩⟩
  have savedLink := (preserve.read liveLink).trans (link'.trans link)
  have keep := kept_before preserve
  have slot : DataAccess p.readable (frame old) 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  obtain ⟨before, t, trace, dec, step, dest, stack, g', mem, tab, obj⟩ :=
    leaveRefused k (keep.mapped image.build.2.2.1 (localFrame.mapped build.2 build.1))
      image.build.2.1 spEq savedLink even slot
  refine ⟨before, t, trace, dec, step, ?_⟩
  unfold Refused
  rw [mem, obj]
  refine ⟨dest, stack.trans (caller old), g'.trans (tls.trans (thread'.trans thread)), tab,
    copy.1.1, keep.mapped image.table.2.2.1 (localFrame.mapped table.2 table.1),
    boxOutside env.frame copy, copy.fields fields, ?_, fun x j alive gap => ?_⟩
  · rw [caller] at older'
    exact (keep.read env.frame.1).trans (older'.trans older)
  · exact (keep.read alive).trans ((localFrame _ _ (inside x j gap)).trans (framed x j alive gap))

end BtcLean.Impl.ISA.RV64.BuildWitness
