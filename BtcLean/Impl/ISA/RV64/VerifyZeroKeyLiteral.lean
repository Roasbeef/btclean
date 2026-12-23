import BtcLean.Impl.ISA.RV64.VerifyZeroKeySource

/-!
  # Reading the commitment with a null public key

  Checked claims:
  * The next token carries exactly the twenty commitment bytes.
  * The inherited stack layout still admits a fourth literal.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)

variable {r : Nat → Word}
open VerifySequenceFixture (kept live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {w u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (protect)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After the hash result is installed, the linked reader
consumes the next 21 bytes, including the direct push opcode. -/
theorem VectorContinued.readEmptyFrom {reserved : Word → Prop} {flags : Word}
    {outer : (Nat → Word) → Memory → Prop}
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (run : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (done : VectorHashed signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (sub : ∀ a, live a → reserved a) (size : hash.length = 20) :
    ∃ u, LiteralRead ptr address array hash signature key w u reserved := by
  have mapped := run.mapped (kept (by decide +kernel)) (away (by decide +kernel))
    (away (by decide +kernel)) done.2.2.2.2.1
  obtain ⟨image, ex⟩ := Eval.executableWindow (code := Eval.body) (off := 0)
    (len := 1408) mapped done.2.2.2.2.2.1 rfl (by decide) (by decide) (by decide +kernel)
  obtain ⟨rd, env⟩ := run.inputsFrom origin sub size
  have endAt := (run.scriptEndFrom origin size).1
  have parse : Script.Token.read 20 (hash ++ [136, 172]) = some (⟨20, hash⟩, [136, 172]) := by
    have read := Script.Token.read_pushEncoding (data := hash) (by omega) [136, 172]
    rw [size] at read
    exact read
  have len : (20 :: (hash ++ [136, 172])).length = 23 := by simp [size]
  obtain ⟨pc, rs, heap⟩ := w
  obtain ⟨_, start, mem, ctrl, rest, r, _, obj, regs, _⟩ := cont
  dsimp only at start mem ctrl rest regs
  subst pc heap
  have top := regs.1.1
  have src := regs.1.2.2.2.2.1.trans obj
  have last := regs.2.2.2.2
  obtain ⟨_, cursor, ⟨refs, _, _, _, empty⟩, _⟩ := ctrl
  obtain ⟨_, _, runtime, place⟩ := supply
  obtain ⟨buf, u, reach, read⟩ :=
    Eval.Payload.read (r := rs) (base := coreRV64EvalScriptBase) (guard := 0x6028)
      (response := respond) (p := permissions)
      (live := protect reserved [(ptr, signature), (address, key),
        (payload 2, Hash160.hash160 key)] array 4)
      image (by rw [top]; exact readable (by decide))
      (by rw [top]; exact writable (by decide) (by decide)) (by rw [top]; decide)
      (by rw [top]; exact refs) (by rw [src, last]; exact endAt)
      (by rw [src]; exact access (by decide)) (by rw [src]; exact access (by decide))
      ex (by rw [top, len]; exact rd) (by rw [last]; exact rest)
      (by rw [top]; exact cursor) (by rw [top, len]; exact away (by decide))
      (by rw [top]; exact away (by decide)) (by rw [len]; exact readable (by decide))
      parse (by simp [size]) (by rw [top]; exact empty)
      (by rw [top, len]; exact env) (by rw [top]; exact runtime)
  change Eval.Payload.Allocated _ _ _ _ _ _ hash.length _ _ at reach
  rw [top, size] at reach
  obtain ⟨rfl, _, _⟩ := place buf u reach
  exact ⟨u, reach, read⟩

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex readable writable access)
open Tokenizer (word)

open VerifySequenceFixture (kept)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {w u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)
open Eval.Payload.Sequence (retain retainedSpan)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked read returns with the interpreter and allocator
text intact, the linked depth multiplier and a spare fourth slot. -/
theorem LiteralRead.emptyLayoutFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (stack : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (done : VectorHashed signature key ptr address array fresh out)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    Eval.Payload.Spare.Layout permissions
      (during (retain reserved items (reader 20) 20) (child sp)) u.mem
      coreRV64EvalScriptBase u.regs array (reader 20) 3 4 20 hash := by
  have store := run.vectorStoreFrom cont res size
  have space := store.contents.2.1.withReader store.contents.2.2 store.reader
  have source := regionSpan reserved space.2.2.2.1.1
  have evalCode := stack.mapped (kept (by decide +kernel)) (away (by decide +kernel))
    (away (by decide +kernel)) done.2.2.2.2.1
  have ex := done.2.2.2.2.2.1
  have inv := stack.mapped (kept (by decide)) (away (by decide)) (away (by decide))
    (origin.inverse size)
  obtain ⟨alloc, ax⟩ :=
    origin.code size .allocate (imageIndex coreRV64OperatorNewBase) rfl (by decide +kernel)
  have allocCode := stack.mapped (kept (by decide)) (away (by decide)) (away (by decide)) alloc
  obtain ⟨_, _, mem, ctrl, _, _, dst, _, regs, _⟩ := cont
  rw [← mem] at evalCode allocCode inv
  have state := run.registers regs
  have top := state.1.1
  have head := state.1.2.2.2.1.trans dst
  obtain ⟨path, _, _, keep, _, _, _, _, data⟩ := run
  rw [regs.1.1] at keep data
  change Core.Output.Holds _ _ _ (reader 20 + word hash.length) hash at data
  rw [size] at data
  have frame := protectSpan (items := [(ptr, signature), (address, key),
    (payload 2, Hash160.hash160 key)]) (array := array) (count := 4)
    (res.span (a := child sp) (n := 1744) (by decide))
  have loaded := Eval.Numeric.ViaNew.mapped path evalCode ex
    (protectSpan (res.span (by decide +kernel)))
  have library := Eval.Numeric.ViaNew.mapped path allocCode ax (protectSpan (res.span (by decide)))
  have factor : Text.Mapped coreRV64InverseThreeBase coreRV64InverseThree u.mem := by
    have span : Span reserved coreRV64InverseThreeBase coreRV64InverseThree.size :=
      res.span (by decide)
    have low : DisjointRead (child sp + -112) 112 coreRV64InverseThreeBase
        coreRV64InverseThree.size := away (by decide)
    have high : DisjointRead (child sp) 1744 coreRV64InverseThreeBase
        coreRV64InverseThree.size := away (by decide)
    intro i hi
    have fit : i + 1 ≤ coreRV64InverseThree.size := hi
    have eq := Kept.external keep (protectSpan (span.field i 1 fit))
      (low.field i 1 fit) (high.field i 1 fit)
    rw [readByte, readByte] at eq
    apply Eq.trans _ (inv i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  refine ⟨loaded, ex, duringSpan (retainedSpan (res.span (by decide +kernel)))
      (away (by decide +kernel)), library, ax, factor, access (by decide),
    duringSpan (retainedSpan (res.span (by decide))) (away (by decide)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Core.StackItems.restrictFresh space.2.1 (fun _ h => h.1), by decide, by decide,
    by decide, duringSpan (prior _ source) (away (by decide)), ?_, ?_, size.le, ?_⟩
  all_goals try simp only [top, head]
  · exact duringSpan (retainedSpan (res.span (by decide))) (away (by decide))
  · exact readable (by decide)
  · decide
  · exact (Kept.slot keep frame 112 (by decide) (by decide) (by decide)).trans ctrl.2.2.1.2.2.2.1
  · exact (Kept.slot keep frame 336 (by decide) (by decide) (by decide)).trans ctrl.2.2.2.1
  · exact (Kept.slot keep frame 344 (by decide) (by decide) (by decide)).trans ctrl.2.2.2.2.1
  · exact duringSpan (retainedSpan (res.span (by decide))) (away (by decide))
  · exact readable (by decide)
  · exact writable (by decide) (by decide)
  · decide
  · exact away (by decide)
  · exact store.header
  · exact away (by decide)
  · rw [size]
    exact space.2.2.1.2.1
  exact data

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
