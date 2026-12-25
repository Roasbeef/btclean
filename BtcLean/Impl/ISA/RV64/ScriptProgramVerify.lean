import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.ProgramVerify

/-!
  # The blocks of verifyWitnessProgram for a script hash on RV64

  For version zero and a program of 32 bytes the function takes the last item
  of the witness as the script. It hashes the script, compares the digest with
  the program and checks that the script parses.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
  * Before the hash the function has found a witness that is not empty and a
    script of at most 10000 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn linkPut put)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The words that the function saves at its entry, for a witness of `count`
items. -/
abbrev entered (link vm wit count cap : Word) : Fields :=
  [(400, 8, wit), (408, 8, count), (416, 8, cap), (392, 8, vm), (0, 8, link)]

/-- The words that the function saves for the witness script. -/
abbrev taken (link vm wit count cap q len room : Word) : Fields :=
  [(176, 8, room), (232, 8, q), (160, 8, len)] ++ entered link vm wit count cap

variable {p : Permissions} {H : GoHeap} {S sp g link vm wit cap prog space q room : Word}
  {D depth cost n size : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The address of the last header. -/
private theorem lastRow (n : Nat) (wit x : Word) :
    word (n + 1) * 24 + (-24 + (wit + x)) = wit + word (24 * n) + x := by
  have h : word (n + 1) * 24 + -24 = word (24 * n) := by
    simp only [word]
    rw [show (24 : Word) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul,
      show (n + 1) * 24 = 24 * n + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [← BitVec.add_assoc, h, ← BitVec.add_assoc, BitVec.add_comm _ wit]

/-- A script of at most 10000 bytes passes the size test. -/
private theorem short (small : size ≤ 10000) :
    ¬ ((BitVec.signExtend 64 (BitVec.truncate 32 10000#64)).toInt < (word size).toInt) := by
  have value : (word size).toNat = size := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (x := word size) (by rw [value]; omega), value,
    show (BitVec.signExtend 64 (BitVec.truncate 32 10000#64)).toInt = 10000 by decide]
  omega

/-- The function enters its frame and asks for the hash of the last item. -/
theorem scriptEnter (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : GoLocals writerAssert p H ⟨S, D, 40⟩ g I start start [(8, 32)] [] 0 s.mem)
    (deep : 384 ≤ D) (pc : s.pc = verify) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (engine : s.regs 10 = vm) (list : s.regs 11 = wit)
    (count : s.regs 12 = word (n + 1)) (few : n ≤ 1000) (more : s.regs 13 = cap)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0) (input : Span I vm 440)
    (program : readLE start (vm + 392) 8 = prog ∧ readLE start (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE start (vm + 384) 8 = 0)
    (row : Span I (wit + word (24 * n)) 24 ∧ Span p.readable (wit + word (24 * n)) 24 ∧
      (wit + word (24 * n)).toNat % 8 = 0)
    (script : readLE start (wit + word (24 * n)) 8 = q ∧
      readLE start (wit + word (24 * n) + 8) 8 = word size ∧
      readLE start (wit + word (24 * n) + 16) 8 = room) (small : size ≤ 10000) :
    CheckedArrives p s fun u =>
      InVerify p H (S - word 384) g (D - 384) I start start btcdRV64Sha256TrampolineBase
        (taken link vm wit (word (n + 1)) cap q (word size) room) 0 u ∧
        u.regs 1 = verify + 418 ∧ u.regs 10 = q ∧ u.regs 11 = word size ∧ u.regs 12 = room := by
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
  have e1 := (get 400 8 (by decide)).trans program.2
  have e3 := (get 384 8 (by decide)).trans version
  have acc (off : Word) (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (vm + off) 8 := Spend.rvSlot read align fits (by decide) even
  simp only [BitVec.ofNat_eq_ofNat] at e0 e1 e3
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
  -- The witness is not empty.
  have number : (word (n + 1)).toNat = n + 1 := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have full : ¬ (word (n + 1) = 0) := fun zero => by
    rw [zero] at number
    exact absurd number (by simp)
  have r1 := (seat.frame.read (row.1.field 8 8 (by decide))).trans script.2.1
  rv_window text ex
  rw [ite_eq_right (by simpa [Btcd.RiscV.put_apply, count] using full)]
  rv_window text ex
  have q2 (m : Memory) (l : Fields) (seat : GoLocals writerAssert p H
      ⟨S - word 384, D - 384, 424⟩ g I start start verifyArea l 0 m) :
      readLE m (wit + word (24 * n)) 8 = q ∧ readLE m (wit + word (24 * n) + 16#64) 8 = room := by
    have r0 := seat.frame.read (row.1.field 0 8 (by decide))
    rw [show wit + word (24 * n) + BitVec.ofNat 64 0 = wit + word (24 * n)
      from BitVec.add_zero _] at r0
    exact ⟨r0.trans script.1, (seat.frame.read (row.1.field 16 8 (by decide))).trans script.2.2⟩
  have row0 := lastRow n wit 0
  have row1 := lastRow n wit 8
  have far (off : Word) (fits : off.toNat + 8 ≤ 24) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (wit + word (24 * n) + off) 8 :=
    Spend.rvSlot row.2.1 row.2.2 fits (by decide) even
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at row0 row1 r1
  simp only [count, list, BitVec.ofNat_eq_ofNat, row1, r1]
  refine ⟨far 8 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using short small)]
  rv_window text ex
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, row0, (q2 _ _ seat).1]
  refine ⟨by simpa using far 0 (by decide) (by decide), ?_⟩
  refine put seat code 232 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat]
  rw [← BitVec.add_assoc wit (word (24 * n)) 16#64, (q2 _ _ seat).2]
  refine ⟨far 16 (by decide) (by decide), ?_⟩
  refine put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide, rfl,
    rfl, rfl⟩

/-- After the hash the function copies the digest within its frame. -/
theorem digestFirst (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 418) l cost s) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (verify + 428) l cost u ∧ u.regs 8 = sp + word 8 ∧
        u.regs 7 = sp + word 304 ∧ u.regs 6 = sp + word 8 + 32 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 428
  refine ⟨_, .refl, ⟨rfl, h.stack, h.thread, h.locals⟩, congrArg (· + _) h.stack,
    congrArg (· + _) h.stack, ?_, rfl⟩
  exact congrArg (· + _) h.stack

/-- The function copies the digest a second time. -/
theorem digestSecond (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 428 + 72) l cost s) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (verify + 512) l cost u ∧ u.regs 7 = sp + word 304 ∧
        u.regs 10 = sp + word 114 ∧ u.regs 6 = sp + word 304 + 32 ∧ u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : verify + 428 + 72 = verify + 500)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 512
  refine ⟨_, .refl, ⟨rfl, h.stack, h.thread, h.locals⟩, congrArg (· + _) h.stack,
    congrArg (· + _) h.stack, ?_, rfl⟩
  exact congrArg (· + _) h.stack

/-- The function compares the digest with the program. -/
theorem digestCompare (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 512 + 72) l cost s)
      (at_ : (392, 8, vm) ∈ l)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0) (input : Span I vm 440)
    (program : readLE start (vm + 392) 8 = prog ∧ readLE start (vm + 400) 8 = 32) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first btcdRV64MemEqualTrampolineBase l cost u ∧
        u.regs 1 = verify + 612 ∧ u.regs 10 = sp + word 114 ∧ u.regs 11 = prog ∧
        u.regs 12 = word 32 ∧ u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : verify + 512 + 72 = verify + 584)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have engine : readLE s.mem (sp + 392) 8 = vm := h.know (392, 8, _) at_
  have e0 := (h.locals.frame.read (input.field 392 8 (by decide))).trans program.1
  have e1 := (h.locals.frame.read (input.field 400 8 (by decide))).trans program.2
  have acc (off : Word) (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (vm + off) 8 := Spend.rvSlot read align fits (by decide) even
  simp only [BitVec.ofNat_eq_ofNat] at engine e0 e1
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, h.stack, engine, e1]
  refine ⟨h.get (q := 392) (k := 8) (by decide), acc 400 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, h.stack, e0]
  exact ⟨acc 392 (by decide) (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩, by change _ + _ = _; decide, rfl, rfl,
    rfl, rfl⟩

/-- After equal digests the function asks whether the script parses. -/
theorem scriptParse {len : Word} (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 612) l cost s) (yes : s.regs 10 = 1)
    (at_ : (392, 8, vm) ∈ l)
    (words : (232, 8, q) ∈ l ∧ (160, 8, len) ∈ l ∧ (176, 8, room) ∈ l)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0) (input : Span I vm 440)
    (version : readLE start (vm + 80) 2 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first btcdRV64CheckScriptParsesBase l cost u ∧
        u.regs 1 = verify + 688 ∧ u.regs 10 = 0 ∧ u.regs 11 = q ∧ u.regs 12 = len ∧
        u.regs 13 = room ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have engine : readLE s.mem (sp + 392) 8 = vm := h.know (392, 8, _) at_
  have w0 : readLE s.mem (sp + 232) 8 = q := h.know (232, 8, _) words.1
  have w1 : readLE s.mem (sp + 160) 8 = len := h.know (160, 8, _) words.2.1
  have w2 : readLE s.mem (sp + 176) 8 = room := h.know (176, 8, _) words.2.2
  have zero := (h.locals.frame.read (input.field 80 2 (by decide))).trans version
  have acc : DataAccess p.readable (vm + 80) 2 :=
    ⟨by rw [BitVec.toNat_add, show (80 : Word).toNat = 80 from rfl]; omega,
      read.field 80 2 (by decide)⟩
  simp only [BitVec.ofNat_eq_ofNat] at engine zero acc w0 w1 w2
  rv_window text ex
  rw [ite_eq_left (by rw [yes]; decide)]
  rv_window text ex
  simp only [BitVec.ofNat_eq_ofNat, h.stack, engine, zero, w0, w1, w2]
  exact ⟨h.get (q := 392) (k := 8) (by decide), acc, h.get (q := 232) (k := 8) (by decide),
    h.get (q := 160) (k := 8) (by decide), h.get (q := 176) (k := 8) (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩, by change _ + _ = _; decide, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The script list is full, so the function calls growslice. -/
theorem scriptGrow {pair : Word}
    (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 688) l cost s) (at_ : (392, 8, vm) ∈ l)
    (nil : s.regs 10 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0) (input : Span I vm 440)
    (list : readLE start (vm + 128) 8 = pair ∧ readLE start (vm + 136) 8 = 2 ∧
      readLE start (vm + 144) 8 = 2) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first btcdRV64GrowSliceTrampolineBase l cost u ∧
        u.mem = s.mem ∧ u.regs 1 = verify + 728 ∧ u.regs 10 = pair ∧ u.regs 11 = 3 ∧
        u.regs 12 = 2 ∧ u.regs 13 = 1 ∧ u.regs 14 = btcdRV64ByteSliceTypeBase := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have engine : readLE s.mem (sp + 392) 8 = vm := h.know (392, 8, _) at_
  have get (off n : Nat) (fits : off + n ≤ 440) := h.locals.frame.read (input.field off n fits)
  have e0 := (get 128 8 (by decide)).trans list.1
  have e1 := (get 136 8 (by decide)).trans list.2.1
  have e2 := (get 144 8 (by decide)).trans list.2.2
  have acc (off : Word) (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (vm + off) 8 := Spend.rvSlot read align fits (by decide) even
  simp only [BitVec.ofNat_eq_ofNat] at engine e0 e1 e2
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

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
