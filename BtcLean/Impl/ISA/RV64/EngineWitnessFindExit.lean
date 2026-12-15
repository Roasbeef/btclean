import BtcLean.Impl.ISA.RV64.EngineWitnessFindPublish

/-!
  # Selecting the returned RV64 script header

  Checked claims:
  * The actual change byte selects the original input header or
    the final move into the retained output.
  * Both exits carry every byte of the indicated slice.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- The header and buffer selected at the two return blocks agree. -/
structure FindExit (h bytes output : List UInt8) (changed : Bool) (t : State) : Prop where
  /-- The original operands, both links and code images remain available. -/
  view : FindView h bytes t.mem
  /-- The changed branch returns through the lower local header. -/
  pc : t.pc = btcdRV64FindAndDeleteBase + (if changed then 428 else 444)
  /-- The scanner still owns its original stack frame. -/
  caller : t.regs 2 = findSP ∧ t.regs 27 = 0x6000
  /-- The result uses the new array only on deletion. -/
  pointer : readLE t.mem (findSP + if changed then 112 else 128) 8 =
    if changed then deletionPtr else 0x9000
  /-- The selected length counts every byte of the actual result. -/
  length : readLE t.mem (findSP + if changed then 88 else 136) 8 = word output.length
  /-- The selected capacity is the whole program length in either case. -/
  capacity : readLE t.mem (findSP + if changed then 96 else 144) 8 = 25
  /-- The selected pointer addresses precisely the returned bytes. -/
  stored : ∀ i (hi : i < output.length),
    t.mem ((if changed then deletionPtr else 0x9000) + word i) = output[i].toBitVec

/-- The path with a deletion checks its empty suffix and performs the
final linked copy. The other path takes the original script header. -/
theorem FindLast.exit (last : FindLast h bytes output changed s)
    (unchanged : changed = false → output = Script.payToPubKeyHashScript h) :
    ∃ t, FindTrace s t ∧ FindFrame s.mem t.mem ∧ FindExit h bytes output changed t := by
  have code := last.view.code 4 rfl
  obtain ⟨u, path, pc, top, g, same⟩ :=
    findDone (changed := changed) code.1 code.2.1 (readable (by decide)) (by decide)
      last.caller.1 last.saved.1
  rw [← last.pc] at path
  have thread := g.trans last.caller.2
  cases changed
  · have equal := unchanged rfl
    subst output
    have view : FindView h bytes u.mem := same.symm ▸ last.view
    refine ⟨u, FindTrace.checked path, by rw [same]; exact fun _ _ _ _ _ => rfl, view,
      pc, ⟨top, thread⟩, view.slots.2.2.1, ?_, view.slots.2.2.2.2.1, view.script⟩
    rw [keyHashLength view.size]
    exact view.slots.2.2.2.1
  obtain ⟨v, trace, frame, site, stack, go, ptr, len, cap, data⟩ :=
    last.publish pc top thread same
  rw [same] at frame
  exact ⟨v, (FindTrace.checked path).trans trace, frame, last.view.after frame,
    site, ⟨stack, go⟩, ptr, len, cap, data⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
