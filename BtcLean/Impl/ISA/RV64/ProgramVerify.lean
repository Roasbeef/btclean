import BtcLean.Impl.ISA.RV64.ProgramScriptRun

/-!
  # The blocks of verifyWitnessProgram for a key hash on RV64

  For version zero, a program of 20 bytes and a witness of two items the
  function builds the key hash script, checks that it parses and appends it to
  the script list.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn linkPut put)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change: its frame and the
spill slots of its arguments. -/
def verifyArea : List (Nat × Nat) := [(0, 384), (392, 32)]

/-- The linked address of the function. -/
abbrev verify : Word := btcdRV64VerifyWitnessProgramBase

/-- The words that the function saves at its entry. -/
abbrev passed (link vm wit cap : Word) : Fields :=
  [(400, 8, wit), (408, 8, 2), (416, 8, cap), (392, 8, vm), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InVerify := ReadyIn 424 verifyArea

variable {p : Permissions} {H : GoHeap} {S sp g link vm wit cap prog room o : Word}
  {D depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- A field of the engine can be read. -/
private theorem field (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0) (off n : Nat)
    (fits : off + n ≤ 440) (width : 0 < n) (even : off % n = 0) (div : 8 % n = 0) :
    DataAccess p.readable (vm + word off) n := by
  refine ⟨?_, read.field off n fits⟩
  have := read.1
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  have d1 : n ∣ 8 := Nat.dvd_of_mod_eq_zero div
  have d2 : n ∣ vm.toNat := d1.trans (Nat.dvd_of_mod_eq_zero align)
  have d3 : n ∣ 2 ^ 64 := d1.trans (by decide)
  rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_mod_of_dvd _ d3]
  exact Nat.mod_eq_zero_of_dvd (d2.add (Nat.dvd_of_mod_eq_zero even))

/-- The function enters its frame and asks for the key hash script. -/
theorem verifyEnter (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : GoLocals writerAssert p H ⟨S, D, 40⟩ g I start start [(8, 32)] [] 0 s.mem)
    (deep : 384 ≤ D) (pc : s.pc = verify) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (engine : s.regs 10 = vm) (list : s.regs 11 = wit)
    (count : s.regs 12 = 2) (more : s.regs 13 = cap)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0) (input : Span I vm 440)
    (program : readLE start (vm + 392) 8 = prog ∧ readLE start (vm + 400) 8 = 20 ∧
      readLE start (vm + 408) 8 = room) (some_ : prog ≠ 0)
    (version : readLE start (vm + 384) 8 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H (S - word 384) g (D - 384) I start start pay (passed link vm wit cap) 0 u ∧
        u.regs 1 = verify + 100 ∧ u.regs 10 = prog ∧ u.regs 11 = 20 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 384, D - 384, 424⟩ g I start start verifyArea [] 0
      s.mem := h.deeper (k := 384) deep rfl
  have base : S + -384 = S - word 384 := (BitVec.sub_eq_add_neg _ _).symm
  have below : (S + -256).toNat = S.toNat - 256 := by
    rw [show S + -256 = S - word 256 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  simp only [engine]
  refine put seat code 392 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [more]
  refine put seat code 416 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [count]
  refine put seat code 408 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  simp only [list]
  refine put seat code 400 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  have get (off n : Nat) (fits : off + n ≤ 440) := seat.frame.read (input.field off n fits)
  have e0 := (get 392 8 (by decide)).trans program.1
  have e1 := (get 400 8 (by decide)).trans program.2.1
  have e2 := (get 408 8 (by decide)).trans program.2.2
  have e3 := (get 384 8 (by decide)).trans version
  have acc (off : Nat) (fits : off + 8 ≤ 440) (even : off % 8 = 0) :=
    field read align off 8 fits (by decide) even (by decide)
  simp only [word, BitVec.ofNat_eq_ofNat] at e0 e1 e2 e3 acc
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, engine, e0, e1]
  refine ⟨acc 400 (by decide) (by decide), acc 392 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, engine, e3]
  refine ⟨acc 384 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  rv_window text ex
  simp only [count]
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, engine, e2]
  exact ⟨acc 408 (by decide) (by decide), _, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩,
    by change _ + _ = _; decide, rfl, rfl⟩

/-- The words that the function saves for the new script. -/
abbrev built (link vm wit cap o : Word) : Fields :=
  [(240, 8, o), (184, 8, 25), (192, 8, 32)] ++ passed link vm wit cap

/-- The function asks whether the new script parses. -/
theorem verifyParse (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 100) (passed link vm wit cap) cost s)
    (nil : s.regs 13 = 0) (size : s.regs 11 = 25) (more : s.regs 12 = 32) (arg : s.regs 10 = o)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0) (input : Span I vm 440)
    (version : readLE start (vm + 80) 2 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first btcdRV64CheckScriptParsesBase
        (built link vm wit cap o) cost u ∧
        u.regs 1 = verify + 128 ∧ u.regs 10 = 0 ∧ u.regs 11 = o ∧ u.regs 12 = 25 ∧
        u.regs 13 = 32 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [nil, ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, more]
  refine put h.locals code 192 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, size]
  refine put seat code 184 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack, arg]
  refine put seat code 240 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have engine : readLE m2 (sp + 392) 8 = vm := seat.holds (392, 8, _) (by simp)
  have zero := (seat.frame.read (input.field 80 2 (by decide))).trans version
  have acc := field read align 80 2 (by decide) (by decide) (by decide) (by decide)
  simp only [word, BitVec.ofNat_eq_ofNat] at engine zero acc
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, h.stack, engine, zero, arg, size, more]
  exact ⟨seat.frame.get (o := 392) (n := 8) (show Slot 424 392 8 by decide), acc, _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide, rfl, rfl, rfl,
    rfl⟩

/-- The script list is full, so the function calls growslice. -/
theorem verifyGrow {pair : Word}
    (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 128) (built link vm wit cap o) cost s)
    (nil : s.regs 10 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0) (input : Span I vm 440)
    (list : readLE start (vm + 128) 8 = pair ∧ readLE start (vm + 136) 8 = 2 ∧
      readLE start (vm + 144) 8 = 2) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first btcdRV64GrowSliceTrampolineBase
        (built link vm wit cap o) cost u ∧ u.mem = s.mem ∧
        u.regs 1 = verify + 168 ∧ u.regs 10 = pair ∧ u.regs 11 = 3 ∧ u.regs 12 = 2 ∧
        u.regs 13 = 1 ∧ u.regs 14 = btcdRV64ByteSliceTypeBase := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have engine : readLE s.mem (sp + 392) 8 = vm := h.know (392, 8, _) (by simp)
  have get (off n : Nat) (fits : off + n ≤ 440) := h.locals.frame.read (input.field off n fits)
  have e0 := (get 128 8 (by decide)).trans list.1
  have e1 := (get 136 8 (by decide)).trans list.2.1
  have e2 := (get 144 8 (by decide)).trans list.2.2
  have acc (off : Nat) (fits : off + 8 ≤ 440) (even : off % 8 = 0) :=
    field read align off 8 fits (by decide) even (by decide)
  simp only [word, BitVec.ofNat_eq_ofNat] at engine e0 e1 e2 acc
  rv_window text ex
  rw [nil, ite_eq_right (by decide)]
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, h.stack, engine, e0, e1, e2]
  refine ⟨h.get (q := 392) (k := 8) (by decide), acc 136 (by decide) (by decide),
    acc 128 (by decide) (by decide), acc 144 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩, rfl,
    by change _ + _ = _; decide, rfl, rfl, rfl, rfl, by change _ + _ = _; decide⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
