import BtcLean.Impl.ISA.RV64.ExecutePushData
import BtcLean.Impl.ISA.RV64.ExecuteSequence
import BtcLean.Impl.ISA.RV64.ScriptHashDropped
import BtcLean.Impl.ISA.RV64.ScriptHashEnded
import BtcLean.Impl.ISA.RV64.ScriptHashLock

/-!
  # Step finishes a script on RV64

  Checked claims:
  * After the last opcode of a script, every run ignores the error of DropN.
  * The premises of the loop hold again.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {m : Memory} {old g vm pair main ra data cap index : Word} {bytes : List UInt8} {t : State}
  {depth d ordinal count : Nat}

/-- Every run finishes the script and drops nothing from the alternate stack. -/
theorem endRun (boxes : Boxes p lib H) (w : World p H I m old g vm pair main depth)
    (tools : Tools p I m) (script : ParseInput p I m old g data cap bytes)
    (size : bytes.length ≤ 10000) (bound : d ≤ 1000)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (after : PushAfter (fun x => I x ∨ H.records x) m old vm main ra g data index bytes
      bytes.length cap.toNat d ordinal count t)
    (room : H.charge 24 ≤ H.room m)
    (next : ∀ u, Ended p H I m t.mem old g vm pair main depth u → Served p lib post u) :
    Served p lib post t := by
  obtain ⟨frame1, grown1, w1⟩ := w.stepped after.kept script
  have script1 : ParseInput p (fun x => I x ∨ H.records x) m old g data cap bytes :=
    script.rebase (fun _ _ => rfl) fun _ => .inl
  have env := w.wide script
  refine Served.block (after.drop script1 env.setup env.images env.held.engine size bound) ?_
  rintro ⟨pc, r, m1⟩ ⟨at_, link, top, thread, -, empty, mem⟩
  dsimp only at at_ link top thread empty mem
  subst pc
  have writes : Framed t.mem m1 vm 440 := by
    rw [mem]
    exact Framed.write (by decide) fun _ _ _ => rfl
  have f0 := w1.frame.fix w1.items
  have own0 := more_inputs w1.engine apart.flip
  obtain ⟨f1, own1⟩ := f0.wrote own0 writes
  have grown2 := wrote_grown f0 own0 writes
  have frame2 := (frame1.wrote w1.engine writes).1
  have both := f1.rebase.fix own1
  have inputs := tools.after frame2 (J := fun x =>
    (I x ∨ Inner main (24 * 1003) x) ∨ Inner vm 440 x) fun _ => Or.inl ∘ Or.inl
  have deep : 56 ≤ depth := le_trans (by decide) w.deep
  have room1 : H.charge 24 ≤ H.room m1 := by
    have := grown1.room
    have := grown2.room
    omega
  refine dropRun (a := ⟨base old, depth, 0⟩) boxes
    (both.enter (d := depth) (top := 0) le_rfl (Nat.zero_le _)) deep inputs.drop inputs.boxJump
    inputs.box inputs.error link top thread empty room1 fun u upc usp ug step => ?_
  have wide := StackArea.Step.widen (a := ⟨base old, depth, 392⟩) step both.held (Nat.zero_le _)
  have kept := GoFrame.stepped both wide
  have grown : H.Grown (H.charge 24) m u.mem := by
    simpa using (grown1.trans grown2).trans wide.grown
  have frame := GoFrame.stepped frame2 wide
  refine next u ⟨upc, usp, ug, w.after frame grown script, frame, grown, fun off k fits far => ?_,
    fun off k fits => ?_, fun off fits => ?_⟩
  · refine (kept.read (inner own1.read.1 fits)).trans ?_
    rw [mem]
    exact (field_apart (at_ := 160) (size := 8) fits (by omega) (by decide)).read_store _ _
  · have span : Span (fun x => (I x ∨ Inner main (24 * 1003) x) ∨ Inner vm 440 x)
        (main + word off) k := (inner (I := I) w.items.read.1 fits).mono fun _ => Or.inl
    exact (kept.read span).trans (writes _ _ (apart.flip.field off k fits))
  · refine (frameKept (a := ⟨base old, depth, 392⟩) f1.rebase step (Nat.zero_le _) fits).trans ?_
    exact writes _ _ (own1.frame f1 (off := off) (l := 8) fits).flip

end BtcLean.Impl.ISA.RV64.ScriptHash
