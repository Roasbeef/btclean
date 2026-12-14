import BtcLean.Impl.ISA.RV64.EvalPayloadSpareLayout

/-!
  # The RV64 allocation at the unused element

  The allocator is required only at the linked request reached by
  this execution. It may use scratch space below sp. The old array,
  caller frame and reader remain live during both calls.

  Checked claims:
  * The return link, stack and requested size are those at the call.
  * A normal response supplies fresh storage and preserves the live reads.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Spare

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp stack array slot buf ptr stop a : Word} {m heap out : Memory}
  {s t u v : State} {r regs : Nat → Word} {d count n k cap : Nat} {bytes : List UInt8}

/-- The allocation target is the pinned operator new at any load bias. -/
theorem newAddress (bias : Word) :
    bias + coreRV64EvalScriptBase + 0x20f6be = bias + coreRV64OperatorNewBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The caller needs a normal response only to the checked request
for exactly n bytes. No verdict or stack update is assumed. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (n : Nat) (s : State) : Prop :=
  ∀ call, CheckedTrace p s call → call.pc = base + 0x20f6be →
    Text.Mapped call.pc coreRV64OperatorNew call.mem →
    TextAccess p call.pc coreRV64OperatorNew.size →
    call.regs 2 = sp → sp.toNat % 16 = 0 → call.regs 1 = base + 1214 →
    call.regs 10 = word n →
    ∃ t, response call = some t ∧ GetOp.Resumes live call t ∧
      Heap.Fresh live p.readable p.writable 0 0 (t.regs 10) n

/-- The interpreter can call memmove only for a multi-byte payload.
The resolved jump slot is held outside the stack array. -/
def Library (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn array : Word) (count n : Nat) (m : Memory) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧
    Memmove.Runtime p (withBuffer live array (24 * count)) fn response

/-- Clearing the new element modifies only the unused slot. -/
theorem blank_frame (m : Memory) (slot : Word) : Framed m (blank m slot) slot 24 := by
  unfold blank
  apply Framed.write (by decide)
  conv => arg 2; arg 2; rw [← show slot + 0 = slot from BitVec.add_zero _]
  iterate 2 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Any live range still belongs to the set extended with the array. -/
theorem prior (span : Span live a k) : Span (withBuffer live array (24 * count)) a k :=
  span.mono fun _ h => .inl h

/-- A normal allocation response returns to the exact continuation,
preserving the insertion point, length and earlier live storage. -/
theorem Layout.allocate (env : Layout p live m base r array buf d count cap bytes)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (path : CheckedTrace p s ⟨base + 1146, regs, m⟩) (held : Held r regs)
    (runtime : Runtime p (withBuffer live array (24 * count)) response base (r 2) bytes.length s) :
    let slot := array + word (24 * d)
    let allLive := withBuffer live array (24 * count)
    ∃ ptr t, Numeric.ViaNew p allLive response (base + 0x20f6be) (base + 1214) (r 2)
      (word bytes.length) ptr s t ∧
      Heap.Fresh allLive p.readable p.writable 0 0 ptr bytes.length ∧
      t.pc = base + 1214 ∧ Held r t.regs ∧ t.regs 8 = slot ∧
      t.regs 20 = word bytes.length ∧ t.regs 10 = ptr ∧
      Heap.Preserved allLive slot 24 m t.mem := by
  have sp := held 2 (by decide)
  have dst := held 9 (by decide)
  have align : (r 2).toNat % 8 = 0 := by have := env.aligned; omega
  have endPtr := env.reader.1.2.1
  rw [BitVec.add_assoc] at endPtr
  obtain ⟨_, write, wa, _⟩ := env.unused
  obtain ⟨call, steps, pc, link, len, save, place, size, same⟩ :=
    request (r := regs) env.image (sp.symm ▸ env.access) (sp.symm ▸ align)
      (dst.symm ▸ env.read) (dst.symm ▸ env.sa) (dst.symm ▸ env.stackHeader)
      env.different write wa (sp.symm ▸ env.off)
      (by rw [sp]; exact endPtr) (sp.symm ▸ env.reader.1.1) pos bound env.exec
  have image : Text.Mapped call.pc coreRV64OperatorNew call.mem := by
    rw [pc]
    exact steps.mapped env.alloc env.entry.2
  have exec : TextAccess p call.pc coreRV64OperatorNew.size := pc.symm ▸ env.entry
  have keep : Held r call.regs := fun j hj => (save j hj).trans (held j hj)
  have top := keep 2 (by decide)
  have checked := path.trans steps
  obtain ⟨back, reply, resume, fresh⟩ := runtime call checked pc image exec top env.aligned link len
  refine ⟨_, back, ⟨call, back, checked, pc, image, exec, top, link, len, reply, resume, rfl,
    .refl⟩, fresh, resume.1.trans link, keep.resume resume,
    (resume.2.1 _ (by decide)).trans place, (resume.2.1 _ (by decide)).trans size, rfl, ?_⟩
  apply Heap.Preserved.respond _ resume.2.2
  rw [same]
  exact Heap.of_framed (blank_frame m _)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Spare
