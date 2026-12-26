import BtcLean.Impl.ISA.RV64.TreePathStart

/-!
  # verifyWitnessProgram before the change of the stacks for a tapscript on RV64

  Checked claims:
  * `Seated.chosen`: with the words of the script in its frame, the function is ready to
    add the script to the list of the engine.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {script : List UInt8} {text : Word} {e depth fee k size : Nat}
  {t : State}

/-- The memory at this place is the reference for the rest of the function. -/
theorem Seated.chosen (H : Seated A lib e depth fee) (mem : t.mem = A.G.start)
    (pc : t.pc = verify + word 2728) (stack : t.regs 2 = A.f) (thread : t.regs 27 = A.G.g)
    (words : FrameWords t.mem A.f (A.chosen (tapSite k) script text size))
    (code : Span (Seen A.G.p A.G.I) text script.length ∧
      ∀ i (h : i < script.length), t.mem (text + word i) = script[i].toBitVec)
    (fits : script.length ≤ size ∧ size < 2 ^ 63) (short : script.length < 2 ^ 31) :
    Chosen A (tapSite k) (fun _ => False) 0 script text size t := by
  have down : StackArea.callee ⟨A.f + word 384, 384 + A.d, 48⟩ 384 A.d 432 = ⟨A.f, A.d, 432⟩ :=
    congrArg (fun b => (⟨b, A.d, 432⟩ : StackArea)) (BitVec.add_sub_cancel _ _)
  have S : Stage A.G ⟨A.f, A.d, 432⟩ A.G.start := by
    have c := H.stage.callee (k := 384) (d := A.d) (top := 432) (by dsimp only; omega)
      (by dsimp only; omega) rfl
    rwa [down] at c
  have mine : ∀ r ∈ A.own, GoOwned A.G.p A.G.H ⟨A.f, A.d, 432⟩ A.G.I r.1 r.2 A.G.start := by
    intro r one
    have c := (H.mine r one).callee H.stage.frame (k := 384) (d := A.d) (top := 432)
      (by dsimp only; omega) (by dsimp only; omega)
    rwa [down] at c
  rw [← mem] at S mine
  exact {
    site := ⟨pc, stack, thread, by
      have P : Phase A.G (fun _ => False) A.f A.d 384 32 A.own A.own A.G.start 0
          (A.chosen (tapSite k) script text size) t.mem :=
        .start (qs := []) ⟨S, words, by rw [mem]; exact .refl, nofun⟩ nofun mine
          (fun r one => ⟨one, fun _ _ => by rw [mem]⟩) H.apart
      exact P⟩
    nil := nofun
    code := ⟨code.1.mono fun _ s => ⟨s.1, .inl s.2⟩, code.2⟩
    size := fits
    short := short }

end BtcLean.Impl.ISA.RV64.WitnessStart
