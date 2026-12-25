import BtcLean.Impl.ISA.TaprootPath
import BtcLean.Impl.ISA.X86.BlockReturn
import BtcLean.Impl.ISA.X86.OutputKeyRun

/-!
  # The control block parser of btcd on x86-64

  This module joins the blocks of parseControlBlockFields with the key parser
  and the conversion of an error.

  Checked claims:
  * The function returns a null error exactly if the BIP341 parser accepts the
    block and the internal key parses.
  * It then returns the parts of the block in registers.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (ControlBlock)

set_option maxRecDepth 32768

/-- What the caller knows after the call. The error is at its stack pointer. -/
def BlockParsed (p : Permissions) (H : GoHeap) (S g link : Word) (bytes : List UInt8) (cost : Nat)
    (s t : State) : Prop :=
  Runs link S g t ∧
    (readLE t.mem S 8 = 0 ↔ ∃ cb, ControlBlock.parse bytes = some cb ∧
      Schnorr.keyParses cb.internalKey = true) ∧
    (readLE t.mem S 8 = 0 → BlockRegs (s.regs 0) (s.regs 1) (readLE s.mem (s.regs 0) 1)
      (bytes.length - 33) t.regs) ∧
    GoEffect p writerAssert H S [(S, 40)] cost s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {S g link : Word} {D e fee most : Nat}
  {I : Word → Prop} {s : State} {bytes : List UInt8}

/-- The function parses a control block. -/
theorem blockRun (tools : TreeTools p lib H I s.mem e fee most) (call : Calls block link S g s)
    (frame : GoFrame p H ⟨S, D, 40⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 160 ≤ D)
    (input : SliceArg p H ⟨S, D, 40⟩ s.mem (s.regs 0) (s.regs 3) (s.regs 1) bytes)
    (small : (s.regs 1).toNat < 2 ^ 63) (short : 32 ≤ most)
    (room : fee + H.charge 24 ≤ H.room s.mem) :
    Served p lib (BlockParsed p H S g link bytes (fee + H.charge 24) s) s := by
  have roomy := input.room
  have wide : GoFrame p H ⟨S, D, 40⟩ g (Among I [(s.regs 0, bytes.length)]) s.mem s.mem :=
    frame.sources fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact input.source
  have tools : TreeTools p lib H (Among I [(s.regs 0, bytes.length)]) s.mem e fee most :=
    tools.widen frame
  have data := Among.span (I := I) (os := [(s.regs 0, bytes.length)])
    (r := (s.regs 0, bytes.length)) input.source.1 (.head _)
  generalize Among I [(s.regs 0, bytes.length)] = J at *
  dsimp only at data
  have user := tools.base.user
  have code := tools.texts (block, btcdAMD64ParseControlBlockFields) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨S, D, 40⟩ g J s.mem s.mem [(0, 40)] [] 0 s.mem :=
    ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have finish {t : State} {c : Nat} (le : c ≤ fee + H.charge 24)
      (run : Runs link (S - word 152 + word 152) g t)
      (verdict : readLE t.mem (S - word 152 + word 152) 8 = 0 ↔
        ∃ cb, ControlBlock.parse bytes = some cb ∧ Schnorr.keyParses cb.internalKey = true)
      (regs : readLE t.mem (S - word 152 + word 152) 8 = 0 → BlockRegs (s.regs 0) (s.regs 1)
        (readLE s.mem (s.regs 0) 1) (bytes.length - 33) t.regs)
      (locals : GoLocals writerAssert p H ⟨S - word 152, D - 152, 192⟩ g J s.mem s.mem blockArea []
        c t.mem) : BlockParsed p H S g link bytes (fee + H.charge 24) s t := by
    rw [BitVec.sub_add_cancel] at run verdict regs
    refine ⟨run, verdict, regs, ?_⟩
    have done := closed (k := 152) (area := [(0, 40)]) (locals.weaken le) wide (by omega)
    simpa [GoLocals.parts, word] using done.effect
  refine .block (blockEnter user code base (by omega) call) fun t ⟨ht, t2, t0, t3, t1⟩ => ?_
  have size := t3.trans input.size
  -- A wrong length ends in one of three errors.
  have fail {k : Nat × Nat} (place : k ∈ blockPlaces) (bad : ControlBlock.parse bytes = none)
      (go : CheckedArrives p t fun u =>
        InBlock p H (S - word 152) g (D - 152) J s.mem s.mem
          (Runs (block + word k.1) (S - word 152) g) [(144, 8, link)] 0 u ∧
          u.regs 2 = t.regs 2) :
      Served p lib (BlockParsed p H S g link bytes (fee + H.charge 24) s) t := by
    refine .block go fun u ⟨hu, u2⟩ => ?_
    refine .block (blockError user code hu (by omega) place (u2.trans t2)) fun v ⟨hv, v0, v3⟩ => ?_
    refine hv.convert (tools.texts _ (by simp [treeTexts])) (tools.constants _
      (by simp [treeConstants])) tools.errors (by omega) v0 v3 (by decide) (by decide)
      (of_decide_eq_true rfl) (by decide) (by omega) fun w hw => ?_
    refine .block (blockReject user code hw place call.canonical) fun x ⟨run, error, locals⟩ =>
      .done (finish (c := 0 + H.charge 24) (by omega) run
        ⟨fun z => absurd z error, fun ⟨cb, got, _⟩ => ?_⟩ (fun z => absurd z error) locals)
    rw [bad] at got
    cases got
  by_cases few : bytes.length < 33
  · exact fail (k := (715, 784)) (by decide) (parse_wrong (.inl few))
      (blockShort code ht size (by omega) few)
  by_cases many : 4129 < bytes.length
  · exact fail (k := (568, 637)) (by decide) (parse_wrong (.inr (.inl many)))
      (blockLong code ht size (by omega) many)
  by_cases odd : (bytes.length - 33) % 32 = 0
  swap
  · exact fail (k := (421, 490)) (by decide) (parse_wrong (.inr (.inr odd)))
      (blockOdd code ht size ⟨by omega, by omega⟩ odd)
  -- The function parses the key.
  obtain ⟨n, count⟩ : ∃ n, bytes.length = 33 + 32 * n := ⟨(bytes.length - 33) / 32, by omega⟩
  have parses := parse_block count (by omega)
  have bound := data.1
  refine .block (blockKey (n := n) user code ht (by omega) ⟨t0, by rw [size, count], t1⟩
    (by omega) ⟨by omega, fun i hi => data.2 i (by omega)⟩) fun u ⟨hu, u0, u3, u1⟩ => ?_
  have grown := hu.locals.effect.grown
  have keySize : ((bytes.drop 1).take 32).length = 32 := by
    rw [List.length_take, List.length_drop]
    omega
  have key := data.field 1 32 (by omega)
  refine (tools.keys.key J s.mem ((bytes.drop 1).take 32) u (hu.run.enter hu.locals.frame
    (tools.texts (_, btcdAMD64SchnorrParsePubKey) (by simp [treeTexts])) (by omega) (by decide))
    (calleeSlice hu.run hu.locals.frame (by rw [keySize]; exact key) (by omega) (by decide) u0
      (by rw [keySize]; exact u3) (by
        rw [keySize, u1, BitVec.toNat_add, show (-1 : Word).toNat = 2 ^ 64 - 1 by decide]
        omega) (by
        rw [keySize]
        exact argument_part (k := 1) (l := 32) (by omega) (by omega) (input.size ▸ input.bytes)))
    (by omega) (fun _ => ?_) (by have := grown.room; omega)).run fun v ⟨back, verdict, effect⟩ => ?_
  · rw [u0]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add, show (1 : Word).toNat = 1 by decide,
      show (0 : Word).toNat = 0 by decide] at this
    omega
  have hv := hu.reply (n := 24) (by omega) back effect (of_decide_eq_true rfl) (by decide)
    (by decide)
  by_cases fine : v.regs 3 = 0
  · refine .block (blockGood user code hv fine ?_ ⟨by omega, small⟩ call.canonical)
      fun x ⟨run, error, regs, locals⟩ => .done (finish (by omega) run
        ⟨fun _ => ⟨_, parses, verdict.mp fine⟩, fun _ => error⟩ (fun _ => ?_) locals)
    · simp only [readLE]
      generalize s.mem _ = b
      bv_decide
    rw [count, Nat.add_sub_cancel_left]
    exact regs
  refine .block (blockFail user code hv fine (by field_mem) call.canonical)
    fun x ⟨run, error, locals⟩ => .done (finish (by omega) run
      ⟨fun z => absurd z error, fun ⟨cb, got, good⟩ => ?_⟩ (fun z => absurd z error) locals)
  rw [parses] at got
  cases got
  exact absurd (verdict.mpr good) fine

end BtcLean.Impl.ISA.X86.Taproot
