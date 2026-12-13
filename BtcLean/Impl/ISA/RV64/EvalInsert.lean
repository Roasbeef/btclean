import BtcLean.Impl.ISA.RV64.EvalSerialize

/-!
  # The second call of the small-number handler

  The stack helper allocates 24 bytes while the byte returned by the
  serializer is already live. Its frame uses the upper 112 bytes of
  the 144-byte area used by the serializer.

  Checked claims:
  * The two helpers call the same operator new with sizes one and 24.
  * The second allocation is disjoint from the serialized byte.
  * The first element retains its payload while the old header is cleared.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 8192

variable {live : Word → Prop} {p : Permissions} {r rs : Nat → Word} {s t : State}
  {m out : Memory} {base low guard canary buf fresh : Word} {n : Nat}
  {response : State → Option State}

/-- Only the helper frame, temporary vector and stack header may change
within the original live set. -/
def Preserved (live : Word → Prop) (low slot stack : Word) (m out : Memory) : Prop :=
  ∀ a j, Outside live low slot a j → DisjointRead stack 24 a j → readLE out a j = readLE m a j

/-- Control returns to EvalScript with one stack vector, an empty temporary,
two distinct allocations and the original live interpreter registers. -/
def Placed (p : Permissions) (live : Word → Prop) (pc low : Word)
    (r : Nat → Word) (m : Memory) (n : Nat) (buf fresh : Word) (t : State) : Prop :=
  t.pc = pc ∧ t.regs 8 = r 2 + 360 ∧
  (∀ j, j ∈ [2, 3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → t.regs j = r j) ∧
  Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
  Output.Header t.mem (r 2 + 360) 0 0 0 ∧
  Output.Header t.mem (r 9) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  Preserved live low (r 2 + 360) (r 9) m t.mem

/-- The second allocator contract applies at the reached move call after
the first allocation. The live set now includes the serialized byte. -/
def SecondRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base low : Word) (r : Nat → Word) (m : Memory) (site : Word := base) : Prop :=
  ∀ buf rs out,
    ViaNew p live response (base + 0x20f198) (base + -0x732 + 192) low 1 buf
      ⟨site, r, m⟩ ⟨base + -0x1a28, rs, out⟩ →
    Number.Allocation live p buf → rs 1 = base + 122 → rs 2 = r 2 →
    rs 10 = r 9 → rs 11 = r 2 + 360 →
    StackMove.Runtime p (owned live buf) response (base + -0x1a28) (low + 32)
      ⟨base + -0x1a28, rs, out⟩

private theorem one (pos : 0 < n) (bound : n ≤ 16) :
    (Script.ScriptNum.encode n).length = 1 := by
  interval_cases n <;> decide +kernel

private theorem moved (pos : 0 < n) (bound : n ≤ 16)
    (env : StackMove.Inputs p live m (arguments r (base + 122) (r 9) (r 2 + 360))
      (base + -0x1a28) (low + 32) guard canary)
    (atLink : Serialized p live base low r m n buf s)
    (link : rs 1 = base + 122) (dst : rs 10 = r 9) (src : rs 11 = r 2 + 360)
    (regs : ∀ j, j ≠ 1 → j ≠ 10 → j ≠ 11 → rs j = s.regs j)
    (done : StackMove.Returned (owned live buf) p rs (low + 32) s.mem
      buf (buf + 1) (buf + 1) fresh t) :
    Placed p live (base + 122) low r m n buf fresh t := by
  obtain ⟨_, slot, original, byte, payload, unchanged⟩ := atLink
  have len := one pos bound
  have holds : Output.Holds s.mem (rs 11) buf (buf + 1) (Script.ScriptNum.encode n) :=
    src.symm ▸ payload
  have transferred : Output.Holds t.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) := by
    have actual : StackMove.Returned (owned live buf) p rs (low + 32) s.mem
        buf (buf + Tokenizer.word (Script.ScriptNum.encode n).length) (buf + 1) fresh t := by
      rw [len]
      exact done
    apply actual.holds holds
    · rw [len]
      exact own live buf
    · rw [len]
      exact byte.1.apart env.frame
    · rw [len, dst]
      exact byte.1.apart env.stackVec.1
    · rw [len, src]
      exact byte.1.apart env.source.1
  obtain ⟨pc, restored, alloc, cleared, _, placed, keep⟩ := done
  rw [src] at cleared
  rw [dst] at placed
  rw [dst, src] at keep
  refine ⟨pc.trans link, restored.2.2.2.2.1.trans
    ((regs 8 (by decide) (by decide) (by decide)).trans slot), ?_,
    byte, alloc, cleared, placed, transferred, ?_⟩
  · obtain ⟨_, a, b, c, _, d, e, f, g, h, i, j, k, l, x, y⟩ := restored
    intro reg hreg
    have old := original reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      apply Eq.trans _ ((regs _ (by decide) (by decide) (by decide)).trans old)
      assumption
  · intro a j range away
    exact (keep a j (range.1.mono (fun _ h => .inl h))
      (range.2.1.storeField 32 112 (by decide)) away range.2.2).trans (unchanged a j range)

/-- The handler uses the same runtime for a byte and an element at the same
operator new entry. Each request has its own size, stack pointer and link. -/
def Both (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base low buf fresh : Word) (s t : State) : Prop :=
  ∃ mid, ViaNew p live response (base + 0x20f198) (base + -0x732 + 192) low 1 buf s mid ∧
    ViaNew p (owned live buf) response (base + 0x20f198) (base + -0x1a28 + 314)
      (low + 32) 24 fresh mid t

/-- The next call moves the new byte vector to the stack, clears its old
header and returns to the interpreter with the encoded payload intact. -/
theorem insert (pos : 0 < n) (bound : n ≤ 16)
    (code : Text.Mapped base dispatch m) (ex : TextAccess p base dispatch.size)
    (safe : Stable live base low (r 2 + 360) (r 9) guard)
    (env : StackMove.Inputs p live m (arguments r (base + 122) (r 9) (r 2 + 360))
      (base + -0x1a28) (low + 32) guard canary)
    (empty : Output.Header m (r 9) 0 0 0)
    {site : Word} (runtime : SecondRuntime p live response base low r m site)
    (path : ViaNew p live response (base + 0x20f198) (base + -0x732 + 192) low 1 buf
      ⟨site, r, m⟩ s)
    (ready : Serialized p live base low r m n buf s) :
    ∃ t fresh, Both p live response base low buf fresh ⟨site, r, m⟩ t ∧
      Placed p live (base + 122) low r m n buf fresh t := by
  obtain ⟨pc, rs, mem⟩ := s
  have dest := ready.1
  dsimp only at dest
  subst pc
  obtain ⟨_, slot, original, byte, payload, keep⟩ := id ready
  dsimp only at slot original payload keep
  obtain ⟨⟨addr, regs, heap⟩, run, entry, link, stack, src, same, held⟩ :=
    callMove (keep.mapped safe.handler code) ex (r := rs)
  dsimp only at entry link stack src same held
  subst addr heap
  have ptr := src.trans slot
  have dst := stack.trans (original 9 (by decide))
  have top := (held 2 (by decide) (by decide) (by decide)).trans (original 2 (by decide))
  have first := path.append run
  have inputs := moveInputs (buf := buf) env safe keep link top dst ptr
  have vacant : Output.Header mem (regs 10) 0 0 0 := by
    rw [dst]
    exact empty.after (fun i hi => keep _ _ (safe.empty.field i 8 hi))
  have input : Output.Header mem (regs 11) buf (buf + 1) (buf + 1) := by
    rw [ptr]
    have header := payload.1
    rw [one pos bound] at header
    exact header
  obtain ⟨call, back, trace, pc, image, exec, sp, ret, size, reply, resume, before, t,
      after, _, step, done⟩ :=
    StackMove.returns_first inputs vacant input (runtime buf regs mem first byte link top dst ptr)
  have alloc : call.pc = base + 0x20f198 := by rw [pc, BitVec.add_assoc]; rfl
  exact ⟨t, back.regs 10, ⟨_, first, call, back, trace, alloc, image, exec, sp, ret, size,
    reply, resume, rfl, after.tail step⟩, moved pos bound env ready link dst ptr held done⟩

end BtcLean.Impl.ISA.RV64.Eval.Numeric
