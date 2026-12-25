import BtcLean.Impl.ISA.X86.KeyPathStore

/-!
  # verifyWitnessProgram calls the Taproot key spend on x86-64

  With one item left the function passes the program, the signature and the
  transaction data of the engine. Nine arguments go in registers, and four words
  go on the stack.

  Checked claims:
  * The function reaches verifyTaprootKeySpend with these arguments.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.X86.Taproot (spend handed zeroAdd addZero)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The arguments of verifyTaprootKeySpend in registers. -/
def passed (m : Memory) (vm wit : Word) : Nat → Word
  | 0 => readLE m (vm + 392) 8
  | 1 => readLE m (vm + 408) 8
  | 3 => readLE m (vm + 400) 8
  | 6 => readLE m (wit + 8) 8
  | 7 => readLE m wit 8
  | 8 => readLE m (wit + 16) 8
  | 9 => vm + 8
  | 10 => readLE m (vm + 72) 8
  | 11 => readLE m (vm + 96) 8
  | _ => 0

/-- Its arguments on the stack: the fetcher, the hash cache and the signature
cache. -/
def pushed (m : Memory) (vm : Word) : Nat → Word
  | 0 => readLE m (vm + 104) 8
  | 1 => readLE m (vm + 112) 8
  | 2 => readLE m (vm + 120) 8
  | _ => readLE m (vm + 88) 8

/-- The words of the frame that the function reads after the call. -/
abbrev keeping (link vm : Word) : Fields := [(392, 8, vm), (384, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link vm wit : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- With one item left the function calls verifyTaprootKeySpend. -/
theorem callRun (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3814) sp g) (keeping link vm)
      cost s) (deep : 8 ≤ depth) (read : Span p.readable vm 440) (rows : Span p.readable wit 24)
    (engine : s.regs 9 = vm) (list : s.regs 13 = wit) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Calls spend (verify + 3902) sp g)
        (handed (pushed s.mem vm) ++ keeping link vm) cost u ∧
        ∀ k ∈ [0, 1, 3, 6, 7, 8, 9, 10, 11], u.regs k = passed s.mem vm wit k := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  have acc (off n : Nat) (fits : off + n ≤ 440) := user.read (read.field off n fits)
  have row (off n : Nat) (fits : off + n ≤ 24) := user.read (rows.field off n fits)
  have row0 := row 0 8 (by decide)
  rw [show wit + BitVec.ofNat 64 0 = wit from BitVec.add_zero _] at row0
  x86_block text
  simp only [zeroAdd, addZero, engine, list, run.stack]
  have at0 : sp = sp + word 0 := (BitVec.add_zero _).symm
  refine ⟨row 8 8 (by decide), row 16 8 (by decide), row0, acc 392 8 (by decide),
    acc 400 8 (by decide), acc 408 8 (by decide), acc 72 8 (by decide), acc 104 8 (by decide),
    acc 112 8 (by decide), acc 120 8 (by decide), acc 96 8 (by decide), acc 88 8 (by decide), ?_⟩
  rw [show storeLE 8 s.mem sp = storeLE 8 s.mem (sp + word 0) by rw [← at0],
    show UserSpan p.writable sp 8 = UserSpan p.writable (sp + word 0) 8 by rw [← at0]]
  refine Taproot.put user seat code 0 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine Taproot.put user seat code 8 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine Taproot.put user seat code 16 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine Taproot.put user seat code 24 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [run.stack]
  refine ⟨Taproot.below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m3) ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩ (by decide), ?_⟩, ?_⟩
  · exact (seat.called deep).forget (by simp [handed, pushed, keeping])
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
