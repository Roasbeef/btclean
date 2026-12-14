import BtcLean.Impl.ISA.RV64.ExecuteVerifierEnter

/-!
  # From RV64 newBaseSigVerifier to the linked parser

  Checked claims:
  * The checked call forwards the engine and both slices unchanged.
  * All three saved words and the caller's enclosing link survive
    the output writes and the JAL.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The engine, both slice headers and the thread pointer are unchanged. -/
def VerifierArgs (r q : Nat → Word) : Prop :=
  q 27 = r 27 ∧ q 16 = r 16 ∧ q 10 = r 10 ∧ q 11 = r 11 ∧ q 12 = r 12 ∧ SecondSliceRegs r q

/-- The constructor jumps directly to parseBaseSigVerifier, setting
its continuation to the instruction following the JAL. -/
theorem verifierJump (mapped :
    Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier m)
    (ex : TextAccess p btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size) :
    CheckedArrives p ⟨btcdRV64NewBaseSigVerifierBase + 128, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigVerifierBase ∧ t.regs 1 = btcdRV64NewBaseSigVerifierBase + 132 ∧
      t.regs 2 = r 2 ∧ VerifierArgs r t.regs ∧ t.mem = m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The constructor retains its link, both saved pointers and the
enclosing link, forwarding all seven argument words to the real parser. -/
theorem callParser (mapped :
    Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier m)
    (ex : TextAccess p btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (safe : DisjointRead sp 616 btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (write : Span p.writable sp 616) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 288) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64NewBaseSigVerifierBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigVerifierBase ∧ t.regs 1 = btcdRV64NewBaseSigVerifierBase + 132 ∧
      t.regs 2 = sp ∧ VerifierArgs r t.regs ∧ Framed m t.mem sp 616 ∧
      readLE t.mem (sp + 0) 8 = r 1 ∧ readLE t.mem (sp + 584) 8 = r 10 ∧
      readLE t.mem (sp + 608) 8 = r 13 ∧
      readLE t.mem (sp + 288) 8 = readLE m (sp + 288) 8) := by
  obtain ⟨t, path, pc, top, ptr, stop, thread, _, vm, key, len, cap, sig, mem⟩ :=
    verifierEnter mapped ex safe write aligned stack guard room
  have first : Framed m t.mem sp 616 := mem.symm ▸ verifierSpills_framed
  have start := first.mapped safe mapped
  have head := region_mapped start 72 56
  have access : TextAccess p (btcdRV64NewBaseSigVerifierBase + 72) clearCode.size := by
    rw [clearCode_verifier]
    exact ⟨by decide, region_span ex.2 (off := 72) (len := 56) (by decide)⟩
  rw [← clearCode_verifier] at head
  have apart : DisjointRead (sp + 296) 288 (btcdRV64NewBaseSigVerifierBase + 72)
      clearCode.size := by
    rw [clearCode_verifier]
    exact region_apart (safe.storeField 296 288 (by decide)) (off := 72) (len := 56) (by decide)
  have align : (sp + 296).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (sp.toNat + 296) % 2 ^ 64 % 8 = 0
    omega
  obtain ⟨u, trace, call, ⟨rsp, tls, engine, k, n, c⟩, tail, frame⟩ :=
    clearRegion head access apart (write.field 296 288 (by decide)) align pc stop ptr
  have kept : Framed m u.mem sp 616 :=
    fun a b h => (frame _ _ (h.storeField 296 288 (by decide))).trans (first a b h)
  obtain ⟨v, jump, target, link, sp', ⟨g, e, data, size, capacity, inputs⟩, leave⟩ :=
    verifierJump (r := u.regs) (kept.mapped safe mapped) ex
  change u.pc = btcdRV64NewBaseSigVerifierBase + 128 at call
  rw [← call] at jump
  refine ⟨v, path.trans (trace.trans jump), target, link, sp'.trans (rsp.trans top),
    ⟨g.trans (tls.trans thread), e.trans (engine.trans vm), data.trans (k.trans key),
      size.trans (n.trans len), capacity.trans (c.trans cap), sig.trans (tail.trans inputs)⟩,
    leave.symm ▸ kept, ?_⟩
  rw [leave]
  rw [frame _ _ (DisjointRead.atOffsets _ (by decide)),
    frame _ _ (DisjointRead.atOffsets _ (by decide)),
    frame _ _ (DisjointRead.atOffsets _ (by decide)),
    frame _ _ (DisjointRead.atOffsets _ (by decide)), mem]
  simp (disch := decide) only [verifierSpills, DisjointRead.read_field, Scan.read_eight, and_self]

end BtcLean.Impl.ISA.RV64.Execute
