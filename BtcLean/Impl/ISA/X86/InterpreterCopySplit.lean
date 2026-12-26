import BtcLean.Impl.ISA.X86.InterpreterCopyCode

/-!
  # The two ways to copy the contents on x86-64

  Checked claims:
  * `sizeZero`, `sizePlus` and `sizeFew`: the tests of the size in the inlined
    copy constructor.
  * `holdSplit`: a block of at most one byte and a longer block can be
    handled one after the other.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {n : Nat} {a b t : Word}

/-- A small size is not negative. -/
theorem sizePlus (short : n ≤ 520) : decide ((word n).toInt < 0) = false := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega)]
  exact decide_eq_false (by omega)

/-- The size of an empty element is zero. -/
theorem sizeZero (short : n ≤ 520) : (a + word n == a) = decide (n = 0) := by
  by_cases none : n = 0
  · simp [none, word]
  · rw [Counts.differ a (n := n) (by omega) (by omega), decide_eq_false none]

/-- The sizes that are copied without a call. -/
theorem sizeFew (short : n ≤ 520) :
    decide ((word n).toInt ≤ (1#64 : Word).toInt) = decide (n ≤ 1) := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
    Counts.value (by omega)]
  have : (1#64 : Word).toInt = 1 := by decide
  exact decide_eq_decide.mpr (by omega)

/-- The code before the copy, for a short and for a longer block. The end of
the block is stored at `e`. -/
theorem holdSplit {fs sp D e : Word} {g : Nat → Word} {back done : Nat} {c : State → Prop}
    {m : Memory}
    {s : State} (keep : Changes [(D, 24)] m s.mem) (first : readLE s.mem D 8 = b)
    (stop : readLE s.mem e 8 = b + word n)
    (few : n ≤ 1 → Changes [(D, 24)] m s.mem → CheckedArrives p s (fun t => Reached fs sp g done
      (if n = 0 then s.mem else storeLE 1 s.mem b (readLE s.mem a 1)) t ∧ c t))
    (more : ¬n ≤ 1 → CheckedArrives p s (fun t =>
      Calling sp fs g s.mem (HeapService.move).base (evalEntry + BitVec.ofNat 64 back) t ∧
        t.regs 7 = b ∧ t.regs 6 = a ∧ t.regs 2 = word n)) :
    CheckedArrives p s (fun t => ∃ heap,
      Changes [(D, 24)] m heap ∧ readLE heap D 8 = b ∧ readLE heap e 8 = b + word n ∧
      if n ≤ 1 then Reached fs sp g done
        (if n = 0 then heap else storeLE 1 heap b (readLE heap a 1)) t ∧ c t
      else Calling sp fs g heap (HeapService.move).base (evalEntry + BitVec.ofNat 64 back) t ∧
        t.regs 7 = b ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  by_cases le : n ≤ 1
  · obtain ⟨user, t, path, post⟩ := few le keep
    refine ⟨user, t, path, _, keep, first, stop, ?_⟩
    rwa [ite_eq_left le]
  · obtain ⟨user, t, path, post⟩ := more le
    refine ⟨user, t, path, _, keep, first, stop, ?_⟩
    rwa [ite_eq_right le]

/-- The code before the request for a block. Without a request the registers
can differ. -/
theorem startSplit {fs sp x5 x12 : Word} {g0 g : Nat → Word} {hold got : Nat} {m : Memory}
    {rs : List (Word × Nat)} {good : (Nat → Word) → Memory → Prop} {s : State}
    {reg : Nat} (keep : Changes rs m s.mem) (h0 : g0 5 = x5 ∧ g0 12 = x12 ∧ good g0 s.mem)
    (h : g 5 = x5 ∧ g 12 = x12 ∧ good g s.mem)
    (none : n = 0 → Changes rs m s.mem → CheckedArrives p s (fun u =>
      Reached fs sp g0 hold s.mem u ∧ u.regs reg = 0))
    (some : n ≠ 0 → CheckedArrives p s (fun u =>
      Calling sp fs g s.mem (HeapService.new).base (evalEntry + BitVec.ofNat 64 got) u ∧
        u.regs 7 = word n)) :
    CheckedArrives p s (fun u => ∃ g heap, g 5 = x5 ∧ g 12 = x12 ∧ Changes rs m heap ∧
      good g heap ∧ Requested fs sp g hold got n heap u reg) := by
  by_cases zero : n = 0
  · obtain ⟨user, t, path, post⟩ := none zero keep
    refine ⟨user, t, path, g0, _, h0.1, h0.2.1, keep, h0.2.2, ?_⟩
    rwa [Requested, ite_eq_left zero]
  · obtain ⟨user, t, path, post⟩ := some zero
    refine ⟨user, t, path, g, _, h.1, h.2.1, keep, h.2.2, ?_⟩
    rwa [Requested, ite_eq_right zero]

/-- The test for a full stack. -/
theorem placeFull {out : Word} {count cap : Nat} (fits : count ≤ cap) (small : cap ≤ 8000512) :
    (out + word (24 * count) == out + word (24 * cap)) = decide (count = cap) ∧
      (out + word (24 * cap) == out + word (24 * count)) = decide (count = cap) := by
  by_cases full : count = cap
  · simp [full]
  · have one : (out + word (24 * count) == out + word (24 * cap)) = false := by
      rw [beq_eq_false_iff_ne]
      intro eq
      have := congrArg BitVec.toNat (BitVec.add_right_inj out |>.mp eq)
      rw [Counts.value (by omega), Counts.value (by omega)] at this
      omega
    rw [Bool.beq_comm (a := out + word (24 * cap)), one, decide_eq_false full]
    exact ⟨rfl, rfl⟩

/-- A push with a full stack and a push with room. -/
theorem roomSplit {x5 x12 : Word} {count cap : Nat} {s : State}
    {P : (Nat → Word) → State → Prop} {Q R : (Nat → Word) → Memory → Prop}
    {T : (Nat → Word) → Memory → State → Prop}
    (full : count = cap → CheckedArrives p s (fun u => ∃ g, g 5 = x5 ∧ g 12 = x12 ∧ P g u))
    (some : ¬count = cap → CheckedArrives p s (fun u => ∃ g heap, g 5 = x5 ∧ g 12 = x12 ∧
      Q g heap ∧ R g heap ∧ T g heap u)) :
    CheckedArrives p s (fun u => ∃ g, g 5 = x5 ∧ g 12 = x12 ∧
      if count = cap then P g u else ∃ heap, Q g heap ∧ R g heap ∧ T g heap u) := by
  by_cases eq : count = cap
  · obtain ⟨user, t, path, g, h5, h12, post⟩ := full eq
    exact ⟨user, t, path, g, h5, h12, by rwa [ite_eq_left eq]⟩
  · obtain ⟨user, t, path, g, heap, h5, h12, post⟩ := some eq
    exact ⟨user, t, path, g, h5, h12, by rw [ite_eq_right eq]; exact ⟨heap, post⟩⟩

end BtcLean.Impl.ISA.X86.Interpreter
