import BtcLean.Impl.ISA.RV64.MemsetRuntime

/-!
  # The four zero fills in VerifyScript

  The fills all lie between the two vector headers and the saved
  canary. Their effects therefore compose with both interpreter calls.

  Checked claims:
  * The temporary stack and the verifier's frame do not overlap.
  * A 32-byte fill in the execution data preserves the six vector
    pointers, all caller saves and every disjoint read.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Memset (Request Filled Via)

variable {p : Permissions} {r : Nat → Word} {m : Memory} {s t : State}
  {sp guard canary fn bias off link : Word}

/-- The temporary stack ends exactly where the caller frame begins. -/
theorem child_apart (sp : Word) : DisjointRead (child sp) 1744 sp 720 := by
  intro i hi
  rw [child, ← BitVec.sub_sub, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.sub_neg,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  change 1744 ≤ (i % 2 ^ 64 + 1744) % 2 ^ 64
  omega

private theorem outsideFill (low : 104 ≤ off.toNat) (high : off.toNat + 32 ≤ 600)
    (frame : BtcLean.Impl.ISA.Scan.Framed (storeLE 32 m (sp + off) 0) t.mem (child sp) 1744) :
    Keeps sp 600 720 m t.mem ∧ Keeps sp 8 104 m t.mem := by
  constructor <;> intro k lo hi
  all_goals
    have fits : k.toNat + 8 ≤ 720 := by omega
    have safe := (child_apart sp).field k.toNat 8 fits
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at safe
    rw [frame _ _ safe]
    apply DisjointRead.read_field
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound := i.isLt
    omega

/-- The live memset call arguments are independent of the contents
of the verifier's two stack headers. -/
def FillArgs (base sp guard : Word) (r : Nat → Word) (link off : Word) (t : State) : Prop :=
  t.pc = (base + (-0x5ed0f2)) &&& ~~~1 ∧ t.regs 1 = base + link ∧
  t.regs 10 = sp + off ∧ t.regs 11 = 0 ∧ t.regs 12 = 32 ∧
  Live r sp guard t.regs

/-- A fill in the execution record leaves both vector headers,
the saved registers and the caller's other disjoint reads unchanged. -/
theorem preservedWords (low : 104 ≤ off.toNat) (high : off.toNat + 32 ≤ 600)
    (stack : s.regs 2 = sp) (dest : s.regs 10 = sp + off) (done : Filled s t)
    (saved : Saved s.mem sp canary r) :
    Preserved sp (r 15) s.mem t.mem ∧ readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
    Keeps sp 56 104 s.mem t.mem ∧ Saved t.mem sp canary r := by
  have frame := done.2.2.2
  rw [stack, dest] at frame
  have ⟨upper, lower⟩ := outsideFill (t := t) low high frame
  refine ⟨?_, lower 8 (by decide) (by decide),
    (fun k lo hi => lower k (by omega) hi), saved.after upper⟩
  intro a n away
  rw [frame _ _ away.2.1]
  have safe := away.1.storeField off.toNat 32 (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at safe
  exact safe.read_store _ _

/-- The filled buffer is inside the caller frame. The runtime may use
temporary storage below the frame while preserving all other reads. -/
theorem preservedFill (low : 104 ≤ off.toNat) (high : off.toNat + 32 ≤ 600)
    (stack : s.regs 2 = sp) (dest : s.regs 10 = sp + off) (done : Filled s t)
    (headers : Stacks sp s.mem) (saved : Saved s.mem sp canary r) :
    Preserved sp (r 15) s.mem t.mem ∧ readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
    Stacks sp t.mem ∧ Saved t.mem sp canary r := by
  obtain ⟨effect, flag, words, intact⟩ := preservedWords low high stack dest done saved
  exact ⟨effect, flag, headers.after words, intact⟩

/-- The loader has resolved the library address. Both the jump slot
and the checked stub stay outside the caller's writes. -/
structure Import (p : Permissions) (m : Memory) (bias sp err fn : Word) : Prop where
  /-- The import stub is present at its relocated address. -/
  text : Text.Mapped (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT m
  /-- The caller may execute the stub. -/
  exec : TextAccess p (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size
  /-- Neither the stacks nor the error slot overlap the stub. -/
  safe : Outside sp err (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size
  /-- The resolved address resides in a readable slot. -/
  read : DataAccess p.readable (bias + coreRV64MemsetSlot) 8
  /-- The slot points to the external function. -/
  resolved : readLE m (bias + coreRV64MemsetSlot) 8 = fn
  /-- The caller cannot overwrite the slot. -/
  stable : Outside sp err (bias + coreRV64MemsetSlot) 8
  /-- The entry address is halfword aligned. -/
  even : fn &&& ~~~1 = fn

/-- The dynamic binding is stable across calls with the verifier's footprint. -/
theorem Import.after {err : Word} {heap : Memory} (h : Import p m bias sp err fn)
    (kept : Preserved sp err m heap) : Import p heap bias sp err fn :=
  { h with text := kept.mapped h.safe h.text,
           resolved := (kept _ _ h.stable).trans h.resolved }

/-- The actual PLT instructions reach the resolved address with a
permitted zero fill request. The runtime contract is applied only at
that address and permits clobbering caller-saved registers. -/
private theorem resolvedFill {response : State → Option State}
    (high : off.toNat + 32 ≤ 600)
    (library : Import p s.mem bias sp (r 15) fn)
    (runtime : Memset.Runtime p fn response)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 16 = 0)
    (readChild : Span p.readable (child sp) 1744)
    (writeChild : Span p.writable (child sp) 1744)
    (baseEven : (bias + coreRV64VerifyScriptBase).toNat % 2 = 0)
    (linkEven : link &&& ~~~1 = link)
    (fill : FillArgs (bias + coreRV64VerifyScriptBase) sp guard r link off s) :
    ∃ t, Via p fn response [sp + off] s t ∧
      t.pc = bias + coreRV64VerifyScriptBase + link ∧ Live r sp guard t.regs ∧
      t.regs 26 = s.regs 26 ∧ t.regs 18 = s.regs 18 ∧
      ∃ u, u.mem = s.mem ∧ u.regs 2 = sp ∧ u.regs 10 = sp + off ∧ Filled u t := by
  obtain ⟨pc, ra, dest, zero, count, live⟩ := fill
  rw [Guard.aligned_add baseEven (by decide), fill_location] at pc
  have entry : (⟨bias + coreRV64MemsetPLTBase, s.regs, s.mem⟩ : State) = s := by rw [← pc]
  have trace := Memset.arrives (r := s.regs) library.text library.read library.resolved
    library.even library.exec
  rw [entry] at trace
  obtain ⟨u, path, atFn, _, _, mem, same⟩ := trace
  have stack : u.regs 2 = sp := (same 2 (by decide) (by decide)).trans live.1
  have arg : u.regs 10 = sp + off := (same 10 (by decide) (by decide)).trans dest
  have ret : u.regs 1 = bias + coreRV64VerifyScriptBase + link :=
    (same 1 (by decide) (by decide)).trans ra
  have fits : off.toNat + 32 ≤ 720 := by omega
  have req : Request p fn u := by
    refine ⟨atFn, library.even, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ret, Guard.aligned_add baseEven linkEven]
    · exact (same 11 (by decide) (by decide)).trans zero
    · exact (same 12 (by decide) (by decide)).trans count
    · rw [stack, aligned]
    · rw [arg]
      simpa using write.field off.toNat 32 fits
    · rw [stack]
      exact readChild
    · rw [stack]
      exact writeChild
    · rw [stack, arg]
      simpa using (child_apart sp).field off.toNat 32 fits
  obtain ⟨t, responseAt, done⟩ := runtime u req
  have both (j : Nat) (h : j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])
      (a : j ≠ 6) (b : j ≠ 28) : t.regs j = s.regs j :=
    (done.2.2.1 j h).trans (same j a b)
  refine ⟨t, ⟨u, t, path, req, arg, responseAt, done, Relation.ReflTransGen.refl⟩,
    done.1.trans ret,
    ?_, both 26 (by decide) (by decide) (by decide), both 18 (by decide) (by decide) (by decide),
    u, mem, stack, arg, done⟩
  simpa (disch := decide) only [Live, both] using live

/-- The linked call to the resolved fill function returns with
the same two vector headers for any incoming stack contents. -/
theorem invokeKeeping {response : State → Option State}
    (library : Import p s.mem bias sp (r 15) fn)
    (runtime : Memset.Runtime p fn response)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 16 = 0)
    (readChild : Span p.readable (child sp) 1744)
    (writeChild : Span p.writable (child sp) 1744)
    (baseEven : (bias + coreRV64VerifyScriptBase).toNat % 2 = 0)
    (linkEven : link &&& ~~~1 = link)
    (low : 104 ≤ off.toNat) (high : off.toNat + 32 ≤ 600)
    (fill : FillArgs (bias + coreRV64VerifyScriptBase) sp guard r link off s)
    (saved : Saved s.mem sp canary r) :
    ∃ t, Via p fn response [sp + off] s t ∧
      t.pc = bias + coreRV64VerifyScriptBase + link ∧ Live r sp guard t.regs ∧
      t.regs 26 = s.regs 26 ∧ t.regs 18 = s.regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧ Preserved sp (r 15) s.mem t.mem ∧
      Keeps sp 56 104 s.mem t.mem ∧ Saved t.mem sp canary r := by
  obtain ⟨t, path, pc, live, ptr, chosen, u, mem, stack, arg, done⟩ :=
    resolvedFill high library runtime write aligned readChild writeChild baseEven linkEven fill
  have saved' : Saved u.mem sp canary r := mem.symm ▸ saved
  obtain ⟨effect, bit, kept, intact⟩ := preservedWords low high stack arg done saved'
  rw [mem] at effect bit kept
  exact ⟨t, path, pc, live, ptr, chosen, bit, effect, kept, intact⟩

/-- The actual PLT instructions reach the resolved address with a
permitted zero fill request. The runtime contract is applied only at
that address and permits clobbering caller-saved registers. -/
theorem invoke {response : State → Option State}
    (library : Import p s.mem bias sp (r 15) fn)
    (runtime : Memset.Runtime p fn response)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 16 = 0)
    (readChild : Span p.readable (child sp) 1744)
    (writeChild : Span p.writable (child sp) 1744)
    (baseEven : (bias + coreRV64VerifyScriptBase).toNat % 2 = 0)
    (linkEven : link &&& ~~~1 = link)
    (low : 104 ≤ off.toNat) (high : off.toNat + 32 ≤ 600)
    (fill : Fill (bias + coreRV64VerifyScriptBase) sp guard r link off s)
    (saved : Saved s.mem sp canary r) :
    ∃ t, Via p fn response [sp + off] s t ∧
      t.pc = bias + coreRV64VerifyScriptBase + link ∧ Live r sp guard t.regs ∧
      t.regs 26 = s.regs 26 ∧ t.regs 18 = s.regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧ Preserved sp (r 15) s.mem t.mem ∧
      Stacks sp t.mem ∧ Saved t.mem sp canary r := by
  obtain ⟨target, ret, buffer, zero, count, args, headers⟩ := fill
  have request : FillArgs (bias + coreRV64VerifyScriptBase) sp guard r link off s :=
    ⟨target, ret, buffer, zero, count, args⟩
  obtain ⟨t, path, pc, live, ptr, chosen, u, mem, stack, arg, done⟩ :=
    resolvedFill high library runtime write aligned readChild writeChild baseEven linkEven request
  have saved' : Saved u.mem sp canary r := mem.symm ▸ saved
  have headers' : Stacks sp u.mem := mem.symm ▸ headers
  obtain ⟨effect, bit, empty, intact⟩ := preservedFill low high stack arg done headers' saved'
  rw [mem] at effect bit
  exact ⟨t, path, pc, live, ptr, chosen, bit, effect, empty, intact⟩

end BtcLean.Impl.ISA.RV64.Verify
