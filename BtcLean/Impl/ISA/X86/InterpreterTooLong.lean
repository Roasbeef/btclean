import BtcLean.Impl.ISA.X86.InterpreterEnterLong
import BtcLean.Impl.ISA.X86.InterpreterLeave

/-!
  # EvalScript on a script that is too long on x86-64

  Before tapscript a script may have at most 10000 bytes. The function
  compares the length before it looks at any opcode.

  Checked claims:
  * `evalTooLong`: a longer script fails with the error for the script size.
    The script stack stays as it is.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {fs exec out : Word} {E : EvalCall} {mine : List (Word × Nat)} {k cap : Nat}
  {rows : List StackRow} {u : State} {post : State → Prop}

/-- EvalScript does not run a script of more than 10000 bytes. -/
theorem evalTooLong (caller : EvalCaller p H lib S base u.mem fs E)
    (entry : EvalEntry p H S base fs E exec out cap rows mine k u) (old : E.version ≠ 3)
    (long : 10000 < E.code.length)
    (statics : ∀ g ∈ staticGuards, readLE u.mem (evalEntry + g) 1 = 1 ∧
      UserSpan p.readable (evalEntry + g) 1 ∧
      ∀ r ∈ entryRanges E exec, Apart r (evalEntry + g, 1))
    (next : ∀ v, EvalDone p H S base u.mem fs E mine k (.error .scriptSize) out cap rows v →
      Served p lib post v) : Served p lib post u := by
  have room := caller.frame.room caller.ses (by decide)
  obtain ⟨t, path, ⟨pc, top, frame, script, tls, df⟩, linked, total, cells, object⟩ :=
    entry.arrives caller statics
  obtain ⟨pcT, r, f, m, fsT⟩ := t
  dsimp only at *
  subst pc tls
  have known : E.version = 0 ∨ E.version = 1 := by
    rcases entry.versions with is | is | is
    · exact .inl is
    · exact .inr is
    · exact absurd is old
  obtain ⟨-, t, path1, pc1, tls1, top1, frame1, -, r14, keep, zeros, status⟩ := enterTooLong
    (err := E.err) linked room frame script caller.objectRead object caller.sized long
    (cells (168#64, 4, E.version) (by simp)) known
    (cells (152#64, 8, E.err) (by simp [openedCells])) caller.errSome
    (span_part caller.ses.write caller.errInside (by decide : 4 < 2 ^ 47))
    caller.errApart.symm.reads (f := f) (fs := fsT)
  have fit : ∀ o ∈ cellSlots (openedCells u.regs E.err E.guard E.back),
      (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by
    simp only [openedCells, cellSlots, List.map_cons, List.map_nil]
    decide
  have away : ∀ r ∈ (E.err, 4) :: spots E.sp scriptSlots,
      ∀ q ∈ spots E.sp (cellSlots (openedCells u.regs E.err E.guard E.back)), Apart r q :=
    List.forall_mem_cons.mpr ⟨fun q mem => (caller.errApart.mono (E.slots fit q mem)).symm,
      spots_apart (by
        simp only [openedCells, cellSlots, List.map_cons, List.map_nil]
        decide)⟩
  have parts : ∀ r ∈ (E.err, 4) :: spots E.sp scriptSlots, ∃ q ∈ entryRanges E exec, Part r q :=
    List.forall_mem_cons.mpr ⟨⟨_, by simp [entryRanges], .refl⟩, entryParts (by decide)⟩
  exact .code (path.trans path1) (entry.leaves (result := .error .scriptSize)
    caller pc1 tls1 (path1.direction.trans df)
    (top1.trans top) frame1 (total.trans (keep.parts parts))
    (Cells.changes (fun v mem => cells v (List.mem_append_left _ mem)) keep away)
    (zeros _ (.head _)) (zeros _ (.tail _ (.head _))) (by rw [r14]; rfl) status
    (fun _ eq => by cases eq) next)

end BtcLean.Impl.ISA.X86.Interpreter
