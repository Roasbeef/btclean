import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.TreeCost
import BtcLean.Impl.ISA.X86.LeafHash
import BtcLean.Impl.ISA.X86.TreeSteps

/-!
  # The leaf hash of btcd on x86-64

  This module joins the blocks of tapLeafHash with the calls between them. The
  library serves the allocator and one method of the buffer. The writer and
  TaggedHash run from their linked code.

  Checked claims:
  * The function writes the BIP341 leaf hash of the leaf version and the script
    to the result area of its caller.
  * It changes only its result area, its spill slots, the unused stack and
    free heap memory.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S g link : Word} {D e fee most : Nat}
  {I : Word → Prop} {s : State} {code : List UInt8} {v : UInt8}

/-- The function writes the leaf hash to the result area. -/
theorem leafRun (tools : TreeTools p lib H I s.mem e fee most) (call : Calls leaf link S g s)
    (frame : GoFrame p H ⟨S, D, 64⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 8 ≤ e ∧ e + 136 ≤ D) (kind : UInt8.ofBitVec ((s.regs 0).truncate 8) = v)
    (script : SliceArg p H ⟨S, D, 64⟩ s.mem (s.regs 3) (s.regs 1) (s.regs 7) code)
    (short : (Script.Sighash.serializeScriptCode code).length + 1 ≤ most)
    (room : leafCost H fee ≤ H.room s.mem) :
    Served p lib (Hashed p H S g link 64 (Script.Taproot.tapLeafHash v code) (leafCost H fee) s)
      s := by
  -- The script becomes an input of the function.
  have wide : GoFrame p H ⟨S, D, 64⟩ g (Among I [(s.regs 3, code.length)]) s.mem s.mem :=
    frame.sources fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact script.source
  have tools : TreeTools p lib H (Among I [(s.regs 3, code.length)]) s.mem e fee most :=
    tools.widen frame
  have data := Among.span (I := I) (os := [(s.regs 3, code.length)])
    (r := (s.regs 3, code.length)) script.source.1 (.head _)
  generalize Among I [(s.regs 3, code.length)] = J at *
  unfold leafCost at room ⊢
  have user := tools.base.user
  have push : 8 ≤ D - 128 := by omega
  have reach : 8 + e ≤ D - 128 := by omega
  have text := tools.texts (leaf, btcdAMD64TapLeafHash) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨S, D, 64⟩ g J s.mem s.mem [(0, 64)] [] 0 s.mem :=
    ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (leafEnter user text base (by omega) call rfl) fun t ⟨ht, t0⟩ => ?_
  refine ht.make tools.base.texts .buffer (tools.base.types .buffer) tools.base.makes reach t0
    (of_decide_eq_true rfl) (by change 0 + H.charge 40 ≤ _; omega)
    (fun t o t0 aligned own _ zero _ ht => ?_) (by decide) (by decide)
  have stage : OnLeaf p H (S - word 128) g (D - 128) J s.mem o _ _ _ 0 [] t :=
    ⟨ht.run, ⟨ht.locals, 0, 0, .empty own (aligned (by decide)) zero⟩, Nat.le_refl _⟩
  refine .block (leafKind user text stage push t0) fun u ⟨hu, u0, u3⟩ => ?_
  -- The leaf version.
  obtain ⟨ptr, cap, buffer⟩ := hu.seat.buffer
  have frame := hu.seat.locals.frame
  refine (tools.base.buffer.byte J s.mem ptr cap [] u (fun _ => id) (fun _ _ => rfl)
    (hu.run.enter frame (tools.base.texts (_, btcdAMD64BufferWriteByte) (by simp [texts])) reach
      (by decide))
    (by rw [u0]; exact (hu.run.buffer frame reach (by decide) buffer).held)
    (by rw [List.length_nil]; omega) (hu.room (fee := fee)
      (by change 0 + H.charge 40 + fee ≤ _; omega))).bind fun t ⟨ret, _, reply, effect⟩ => ?_
  rw [u0] at reply effect
  have ht := hu.back push buffer ret reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  have byte : UInt8.ofBitVec ((u.regs 3).truncate 8) = v := by
    rw [u3, ← kind]
    refine congrArg UInt8.ofBitVec ?_
    generalize s.regs 0 = x
    bv_decide
  rw [byte] at ht
  -- The script with its length.
  refine Served.block (leafScript user text ht push) fun t ⟨ht, t0, t3, t1, t7, t6, t8⟩ => ?_
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  have frame := ht.seat.locals.frame
  have length := script.length
  have source : Source p H ⟨S - word 128, D - 128, 192⟩ t.mem (s.regs 3) code.length :=
    .input frame (data.mono fun _ h => h.1) (data.mono fun _ h => h.2)
  refine (tools.base.writers.script J s.mem ptr cap [v] code t (fun _ => id)
    (fun _ _ => rfl)
    (ht.run.enter frame
    (tools.texts (_, btcdAMD64WriteVarBytes) (by simp [treeTexts])) reach (by decide)) t0
    ((tools.base.constants (btcdAMD64WriterITabBase, btcdAMD64WriterITab)
      (by simp [constants])).now frame)
    (by rw [t3]; exact (ht.run.buffer frame reach (by decide) buffer).held) ?_ t1
    (t6.trans script.size) (by rw [t8]; exact script.room)
    (by rw [t7]; exact ht.run.source frame reach (by decide) source)
    ?_ ?_ (ht.room (fee := fee) (by change 0 + H.charge 40 + fee + fee ≤ _; omega))).bind
    fun u ⟨ret, _, reply, effect⟩ => ?_
  · rw [List.length_singleton]
    omega
  · rw [t3, t7]
    exact fun r mem i hi => (buffer.fresh r mem).1.apart _ (data.2 i hi).2
  · rw [t7, t6]
    exact (frame.argument (by rw [length]; exact data.mono fun _ h => h.2)).trans script.bytes
  rw [t3] at reply effect
  have hu := ht.back push buffer ret reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  -- The tagged hash.
  obtain ⟨N, digest⟩ : ∃ N, N = [v] ++ Script.Sighash.serializeScriptCode code := ⟨_, rfl⟩
  have size : N.length ≤ most := by
    rw [digest, List.length_append, List.length_singleton]
    omega
  rw [List.nil_append, ← digest] at hu
  obtain ⟨ptr, cap, buffer⟩ := hu.seat.buffer
  have hu := hu.relax (l' := [(80, 8, o), (120, 8, link)]) (by simp) (Nat.le_refl _)
    (Nat.le_refl _)
  refine Served.block (leafMessage user text (tools.tags .leaf).1 hu push buffer)
    fun t ⟨ht, buffer, t0, t3, t1, t7, t6, _⟩ => ?_
  have own : GoOwned p H ⟨S - word 128, D - 128, 192⟩ J ptr cap.toNat t.mem :=
    { buffer.data with apart := buffer.data.apart }
  have ready : InLeaf p H (S - word 128) g (D - 128) J s.mem s.mem
      (Calls btcdAMD64TaggedHashBase (leaf + 261) (S - word 128) g) _ _ t :=
    ⟨ht.run, ht.seat.locals⟩
  refine ready.tagged tools .leaf reach (msg := N) t0 ⟨t3, t1⟩ t7 t6 (off := 88)
    (by decide) (by decide) (.head _) (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (user.legal buffer.data.read buffer.holds.fits) own buffer.holds.fits
    buffer.holds.bytes size (of_decide_eq_true rfl)
    (by decide) (by change 0 + H.charge 40 + fee + fee + fee ≤ _; omega)
    fun u hu fresh _ hash => ?_
  refine .block (leafReturn user text hu (by simp) call.canonical fresh)
    fun w ⟨run, bytes, locals⟩ => .done ⟨?_, ?_, ?_⟩
  · rwa [BitVec.sub_add_cancel] at run
  · rw [BitVec.sub_add_cancel] at bytes
    rw [bytes, hash, digest]
    rfl
  have done := closed (k := 128) (area := [(0, 64)]) (locals.weaken
    (more := H.charge 40 + fee + fee + fee)
    (by change 0 + H.charge 40 + fee + fee + fee ≤ _; omega)) wide (by omega)
  simpa [GoLocals.parts, word] using done.effect

end BtcLean.Impl.ISA.X86.Taproot
