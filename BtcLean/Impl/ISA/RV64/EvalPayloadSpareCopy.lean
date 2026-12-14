import BtcLean.Impl.ISA.RV64.EvalPayloadSpareData

/-!
  # Resuming the RV64 push after the byte copy

  The one-byte branch joins the bulk path immediately after the
  instruction that moves the library result into a5. The checked
  path must include that instruction only for the bulk copy.

  Checked claims:
  * The library link, arguments and jump slot come from the actual code.
  * Both paths deliver the reader bytes and preserve the live set.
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

open StackCopy (prepared)

/-- The runtime edge is used exactly for a copy of more than one
byte. The following instruction moves the returned destination. -/
def ViaCopy (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf ptr : Word) (n : Nat) (s t : State) : Prop :=
  if n = 1 then CheckedTrace p s t else
    ∃ back, Memmove.Via p live response fn (base + 1256) sp buf ptr n s back ∧
      CheckedTrace p back t

/-- Both paths join with the copy destination in a5. Every live
byte, including the prepared slot, survives the transfer. -/
def Copied (live : Word → Prop) (base slot buf ptr : Word)
    (n : Nat) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 1258 ∧ Held r t.regs ∧ t.regs 8 = slot ∧ t.regs 20 = word n ∧
  t.regs 15 = ptr ∧ Keeps live (prepared m slot ptr n) t.mem ∧
    ∀ i, i < n → t.mem (ptr + word i) = (prepared m slot ptr n) (buf + word i)

private theorem single (copy : Copy.Prefix m out buf ptr 1 1)
    (free : Span (fun a => ¬live a) ptr 1) : Keeps live m out := by
  intro a ha
  have apart : DisjointRead ptr 1 a 1 := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    by_contra! hit
    have bad := free.2 _ hit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm ptr,
      BitVec.sub_add_cancel, BitVec.add_zero] at bad
    exact bad ha
  simpa using copy.1.byte apart (i := 0) (by decide)

private theorem moveResult (mapped : Text.Mapped base coreRV64EvalScript m)
    (exec : TextAccess p base coreRV64EvalScript.size) :
    CheckedArrives p ⟨base + 1256, regs, m⟩ (fun t =>
      t.pc = base + 1258 ∧ t.mem = m ∧ t.regs 15 = regs 10 ∧
        ∀ j, j ≠ 15 → t.regs j = regs j) := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have image := region_mapped mapped 0 1408
  have fetch := region_span exec.2 fits
  rw [BitVec.add_zero] at image fetch
  have ex : TextAccess p base body.size := ⟨exec.1, fetch⟩
  change Text.Mapped base body m at image
  rv_block image 1258
  exact ⟨_, .refl, rfl, rfl, rfl, fun j hj => by simp [put_apply, hj]⟩

/-- The RV64 runtime returns the integer registers that carry
the reader, stack, counters, script and error state. -/
theorem Held.resume (h : Held r s.regs) (back : GetOp.Resumes live s t) : Held r t.regs := by
  intro j hj
  refine (back.2.1 j ?_).trans (h j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

/-- On the actual allocation response the checked transfer
reaches the shared write of the element finish pointer. A bulk
copy requires the loaded jump slot and the library contract. -/
theorem copy (path : CheckedTrace p s t) (initial : s.mem = m)
    (site : Transfer (bias + coreRV64EvalScriptBase) slot buf ptr n r m t)
    (image : Text.Mapped (bias + coreRV64EvalScriptBase) coreRV64EvalScript s.mem)
    (exec : TextAccess p (bias + coreRV64EvalScriptBase) coreRV64EvalScript.size)
    (code : Span live (bias + coreRV64EvalScriptBase) coreRV64EvalScript.size)
    (aligned : (r 2).toNat % 16 = 0) (pos : 0 < n) (bound : n ≤ 520)
    (read : Span p.readable buf n) (source : Span live buf n)
    (write : Span p.writable ptr n) (free : Span (fun a => ¬live a) ptr n)
    (lib : StackCopy.Import p live response bias fn slot n m) :
    ∃ u, ViaCopy p live response (bias + coreRV64EvalScriptBase) fn (r 2) buf ptr n s u ∧
      Copied live (bias + coreRV64EvalScriptBase) slot buf ptr n r m u := by
  obtain ⟨held, point, size, branch⟩ := site
  unfold ViaCopy
  by_cases one : n = 1
  · subst n
    rw [ite_eq_left rfl] at branch
    obtain ⟨pc, dst, bytes⟩ := branch
    exact ⟨t, by rw [ite_eq_left rfl]; exact path, pc, held, point, size,
      dst, single bytes free, bytes.2⟩
  rw [ite_eq_right one] at branch
  obtain ⟨pc, link, dst, src, len, same⟩ := branch
  have target : bias + coreRV64EvalScriptBase + -6191744 = bias + coreRV64MemmovePLTBase := by
    rw [BitVec.add_assoc]; rfl
  rw [target] at pc
  have top := held 2 (by decide)
  have many : 1 < n := by omega
  obtain ⟨⟨mapped, ex, slotRead, value, bit⟩, runtime, gap⟩ := lib many
  have loaded : Memmove.Resolved p bias fn t.mem := by
    refine ⟨path.mapped (initial.symm ▸ mapped) ex.2, ex,
      slotRead, ?_, bit⟩
    rw [same, StackCopy.prepared_frame _ _ _ _ _ _ gap, value]
  have even : t.regs 1 &&& ~~~1 = t.regs 1 := by
    rw [link]
    exact Guard.aligned_add exec.1 (by decide)
  obtain ⟨u, via, result⟩ := Memmove.invoke loaded runtime (top.symm ▸ aligned) even len
    many bound (src.symm ▸ read) (src.symm ▸ source) (dst.symm ▸ write) (dst.symm ▸ free)
  have eta : (⟨bias + coreRV64MemmovePLTBase, t.regs, t.mem⟩ : State) = t := by rw [← pc]
  rw [eta] at via result
  rw [link, top, src, dst] at via
  obtain ⟨back, val, bytes⟩ := result
  have pc' := back.1.trans link
  have text := back.2.2.mapped code (path.mapped image exec.2)
  obtain ⟨v, tail, endPC, out, value, rest⟩ := moveResult (regs := u.regs) text exec
  rw [pc'.symm] at tail
  rw [src, dst, same] at bytes
  refine ⟨v, by rw [ite_eq_right one]; exact ⟨u, via.prepend path, tail⟩, endPC, ?_, ?_, ?_,
    value.trans (val.trans dst), ?_, ?_⟩
  · intro j hj
    apply Eq.trans _ (held.resume back j hj)
    apply rest
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  · rw [rest _ (by decide), back.2.1 _ (by decide), point]
  · rw [rest _ (by decide), back.2.1 _ (by decide), size]
  · rw [out, ← same]
    exact back.2.2
  · rw [out]
    exact bytes

end BtcLean.Impl.ISA.RV64.Eval.Payload.Spare
