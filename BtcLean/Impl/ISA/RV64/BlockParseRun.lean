import BtcLean.Impl.ISA.RV64.BlockParse
import BtcLean.Impl.ISA.RV64.OutputKeyRun
import BtcLean.Impl.ISA.TaprootPath

/-!
  # The control block parser of btcd on RV64

  This module joins the blocks of parseControlBlockFields with the key parser
  and the conversion of an error.

  Checked claims:
  * The function returns a null error exactly if the BIP341 parser accepts the
    block and the internal key parses.
  * It then returns the parts of the block in registers.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (ControlBlock)

set_option maxRecDepth 32768

/-- What the caller knows after the call. -/
def BlockParsed (p : Permissions) (H : GoHeap) (bytes : List UInt8) (cost : Nat) (s t : State) :
    Prop :=
  Back s t ∧
    (t.regs 8 = 0 ↔ ∃ cb, ControlBlock.parse bytes = some cb ∧
      Schnorr.keyParses cb.internalKey = true) ∧
    (t.regs 8 = 0 → BlockRegs (s.regs 10) (s.regs 12) (readLE s.mem (s.regs 10) 1)
      (bytes.length - 33) t.regs) ∧
    GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] cost s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {D e fee most : Nat} {I : Word → Prop}
  {s : State} {bytes : List UInt8}

/-- The function parses a control block. -/
theorem blockRun (tools : TreeTools p lib H I s.mem e fee most) (pc : s.pc = block)
    (frame : GoFrame p H ⟨s.regs 2, D, 32⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 144 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (input : SliceArg p H ⟨s.regs 2, D, 32⟩ s.mem (s.regs 10) (s.regs 11) (s.regs 12) bytes)
    (small : (s.regs 12).toNat < 2 ^ 63) (short : 32 ≤ most)
    (room : fee + H.charge 24 ≤ H.room s.mem) :
    Served p lib (BlockParsed p H bytes (fee + H.charge 24) s) s := by
  have roomy := input.room
  have wide : GoFrame p H ⟨s.regs 2, D, 32⟩ (s.regs 27) (Among I [(s.regs 10, bytes.length)])
      s.mem s.mem := frame.sources fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact input.source
  have tools : TreeTools p lib H (Among I [(s.regs 10, bytes.length)]) s.mem e fee most :=
    tools.widen frame
  have data := Among.span (I := I) (os := [(s.regs 10, bytes.length)])
    (r := (s.regs 10, bytes.length)) input.source.1 (.head _)
  generalize Among I [(s.regs 10, bytes.length)] = J at *
  dsimp only at data
  have code := tools.texts (block, btcdRV64ParseControlBlockFields) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 32⟩ (s.regs 27) J s.mem s.mem [(8, 24)] [] 0
      s.mem := ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have finish {t : State} {c : Nat} (le : c ≤ fee + H.charge 24)
      (tpc : t.pc = s.regs 1) (t2 : t.regs 2 = s.regs 2 - word 144 + 144)
      (t27 : t.regs 27 = s.regs 27)
      (verdict : t.regs 8 = 0 ↔ ∃ cb, ControlBlock.parse bytes = some cb ∧
        Schnorr.keyParses cb.internalKey = true)
      (regs : t.regs 8 = 0 → BlockRegs (s.regs 10) (s.regs 12) (readLE s.mem (s.regs 10) 1)
        (bytes.length - 33) t.regs)
      (locals : GoLocals writerAssert p H ⟨s.regs 2 - word 144, D - 144, 176⟩ (s.regs 27) J s.mem
        s.mem blockArea [] c t.mem) : BlockParsed p H bytes (fee + H.charge 24) s t :=
    ⟨⟨tpc, t2.trans (BitVec.sub_add_cancel _ _), t27⟩, verdict, regs,
      ((locals.weaken le).higher (k := 144) (a := ⟨s.regs 2, D, 32⟩) (area := [(8, 24)]) (l := [])
        wide (by dsimp only; omega)).effect⟩
  refine .block (blockEnter code base (by omega) pc rfl rfl rfl) fun t ⟨ht, t5, tr⟩ => ?_
  have size := (tr 11 (by decide) (by decide)).trans input.size
  -- A wrong length ends in one of three errors.
  have fail {k : Nat × Nat} (place : k ∈ blockPlaces) (bad : ControlBlock.parse bytes = none)
      (go : CheckedArrives p t fun u =>
        InBlock p H (s.regs 2 - word 144) (s.regs 27) (D - 144) J s.mem s.mem (block + word k.1)
          [(0, 8, s.regs 1)] 0 u ∧ u.regs 5 = t.regs 5) :
      Served p lib (BlockParsed p H bytes (fee + H.charge 24) s) t := by
    refine .block go fun u ⟨hu, u5⟩ => ?_
    refine .block (blockError code hu place (u5.trans t5)) fun v ⟨hv, v1, v10, v11⟩ => ?_
    refine hv.convert (tools.texts _ (by simp [treeTexts])) (tools.texts _ (by simp [treeTexts]))
      (tools.constants _ (by simp [treeConstants])) tools.errors (by omega) v1 ?_ v10 v11
      (by decide) (by decide) (by decide) (of_decide_eq_true rfl) (by decide) (by omega)
      fun w hw => ?_
    · simp only [blockPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
      rcases place with rfl | rfl | rfl <;> decide
    refine .block (blockReject code hw place (.head _) even) fun x ⟨xpc, x2, x27, x8, xm⟩ =>
      .done (finish (c := 0 + H.charge 24) (by omega) xpc x2 x27
      ⟨fun z => absurd z x8, fun ⟨cb, got, _⟩ => ?_⟩
        (fun z => absurd z x8) ?_)
    · rw [bad] at got
      cases got
    rw [xm]
    exact hw.locals.forget (List.forall_mem_nil _)
  by_cases few : bytes.length < 33
  · exact fail (k := (534, 598)) (by decide) (parse_wrong (.inl few))
      (blockShort code ht size (by omega) few)
  by_cases many : 4129 < bytes.length
  · exact fail (k := (430, 494)) (by decide) (parse_wrong (.inr (.inl many)))
      (blockLong code ht size (by omega) many)
  by_cases odd : (bytes.length - 33) % 32 = 0
  swap
  · exact fail (k := (326, 390)) (by decide) (parse_wrong (.inr (.inr odd)))
      (blockOdd code ht size ⟨by omega, by omega⟩ odd)
  -- The function parses the key.
  obtain ⟨n, count⟩ : ∃ n, bytes.length = 33 + 32 * n := ⟨(bytes.length - 33) / 32, by omega⟩
  have parses := parse_block count (by omega)
  have bound := data.1
  refine .block (blockKey (n := n) code ht ⟨tr 10 (by decide) (by decide), by rw [size, count],
    tr 12 (by decide) (by decide)⟩ (by omega) ⟨by omega, fun i hi => data.2 i (by omega)⟩)
    fun u ⟨hu, u1, u10, u11, u12⟩ => ?_
  have grown := hu.locals.effect.grown
  have keySize : ((bytes.drop 1).take 32).length = 32 := by
    rw [List.length_take, List.length_drop]
    omega
  have key := data.field 1 32 (by omega)
  refine (tools.keys.key J s.mem ((bytes.drop 1).take 32) u
    (hu.enter (tools.texts (btcdRV64SchnorrParsePubKeyBase, btcdRV64SchnorrParsePubKey)
      (by simp [treeTexts])) u1 (by decide) (by omega) (by decide))
    (inputSlice hu.locals.frame (by rw [keySize]; exact key) hu.stack (by omega) (by decide) u10
      (by rw [keySize]; exact u11) (by
        rw [keySize, u12, BitVec.toNat_add, show (-1 : Word).toNat = 2 ^ 64 - 1 by decide]
        omega) (by
        rw [keySize]
        exact argument_part (k := 1) (l := 32) (by omega) (by omega) (input.size ▸ input.bytes)))
    (by omega) (fun _ => ?_) (by have := grown.room; omega)).run fun v ⟨back, verdict, effect⟩ => ?_
  · rw [u10]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add, show (1 : Word).toNat = 1 by decide,
      show (0 : Word).toNat = 0 by decide] at this
    omega
  have hv := hu.reply u1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  by_cases fine : v.regs 11 = 0
  · refine .block (blockGood code hv fine ⟨by omega, small⟩ even)
      fun x ⟨xpc, x2, x27, x8, regs, locals⟩ => .done (finish (by omega) xpc x2 x27
        ⟨fun _ => ⟨_, parses, verdict.mp fine⟩, fun _ => x8⟩ (fun _ => ?_) locals)
    rw [count, Nat.add_sub_cancel_left]
    exact regs
  refine .block (blockFail code hv fine (List.mem_of_getElem? (i := 6) rfl) even)
    fun x ⟨xpc, x2, x27, x8, locals⟩ => .done (finish (by omega) xpc x2 x27
      ⟨fun z => absurd z x8, fun ⟨cb, got, good⟩ => ?_⟩ (fun z => absurd z x8) locals)
  rw [parses] at got
  cases got
  exact absurd (verdict.mpr good) fine

end BtcLean.Impl.ISA.RV64.Taproot
