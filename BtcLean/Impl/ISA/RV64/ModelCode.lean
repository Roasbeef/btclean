import BtcLean.Impl.ISA.RV64.CheckGiven
import BtcLean.Impl.ISA.RV64.DoubleHashImage
import BtcLean.Impl.ISA.RV64.GoRuntimeWitness
import BtcLean.Impl.ISA.RV64.LoopServices
import BtcLean.Impl.ISA.RV64.LoopWitnessNeeds
import BtcLean.Impl.ISA.RV64.ModelLinked
import BtcLean.Impl.ISA.RV64.ModelMemory
import BtcLean.Impl.ISA.RV64.SigCacheHeld

/-!
  # The example memory holds the code of btcd's whole script loop on RV64

  Checked claims:
  * The example memory holds the code and the constants of the loop, of every
    opcode, of the segwit verifier and of the witness programs.
  * One library meets the contracts of the segwit verifier.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (names_rv64)

set_option maxRecDepth 65536

variable {c : Scene} {t : Word × Array (BitVec 8)}

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

/-- Check a list entry by entry. -/
local macro "find_symbols" l:ident : tactic => `(tactic| (
  repeat refine List.forall_mem_cons.mpr ⟨by find_symbol $l, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil))

/-- The functions of the loop and of the opcodes. -/
theorem texts_sub : ∀ t ∈ loopTexts ++ runtimeTexts ++ stackTexts ++ opcodeTexts ++ hashTexts,
    t ∈ code := by
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · unfold loopTexts
    find_symbols code
  · unfold runtimeTexts
    find_symbols code
  · unfold stackTexts
    find_symbols code
  · unfold opcodeTexts
    find_symbols code
  unfold hashTexts
  find_symbols code

/-- The type descriptors of the loop. -/
theorem types_sub : ∀ t ∈ loopTypes, t ∈ data := by
  unfold loopTypes
  find_symbols data

/-- The functions of the signature opcodes. -/
theorem check_texts : ∀ t ∈ Multisig.texts ++ OpCheckSig.texts, t ∈ code := by
  simp only [Multisig.texts, OpCheckSig.texts, BaseVerify.texts, Removal.texts, Push.texts,
    Deletion.texts, Legacy.texts, Separators.texts, Clone.texts, SigParse.texts,
    List.cons_append, List.nil_append]
  find_symbols code

/-- The constants of the signature opcodes. -/
theorem check_datas : ∀ t ∈ (btcdRV64ScriptErrorPointerTypeBase, btcdRV64ScriptErrorPointerType) ::
    Multisig.datas, t ∈ data := by
  simp only [Multisig.datas, SigParse.data, Legacy.types, Clone.types, List.cons_append,
    List.nil_append]
  find_symbols data

/-- The functions of the segwit verifier. -/
theorem witness_sub : ∀ t ∈ OpCheckSig.witnessTexts, t ∈ code := by
  simp only [OpCheckSig.witnessTexts, WitnessVerify.segwitTexts, HashDriver.texts,
    SegwitOutput.texts, List.cons_append, List.nil_append]
  find_symbols code

/-- The constants of the double hash. -/
theorem driver_sub : ∀ t ∈ HashDriver.constants, t ∈ data := by
  simp only [HashDriver.constants, GoType.base, GoType.image]
  find_symbols data

/-- The type descriptors of the allocator. -/
theorem type_sub (k : GoType) : (k.base, k.image) ∈ data := by
  cases k <;> simp only [GoType.base, GoType.image] <;> find_symbol data

/-- The code and the constants of the double hash. -/
theorem images_sub : ∀ t ∈ Digest.images, t ∈ code ++ data := by
  simp only [Digest.images, Digest.constantParts, HashDriver.constants, Wire.closureTables,
    Wire.tagTables, GoType.base, GoType.image,
    HashDriver.texts, Wire.borrowTexts, Wire.deferTexts, Wire.texts, Wire.tagTexts,
    List.cons_append, List.nil_append]
  repeat refine List.forall_mem_cons.mpr ⟨by
    first
    | (apply List.mem_append_left; find_symbol code; done)
    | (apply List.mem_append_right; find_symbol data), ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- The write barrier is off. -/
theorem barrier_off (l : c.Fits) : readLE c.start btcdRV64Barrier 4 = 0 := by
  have byte (k : Nat) (lt : k < 8) : c.start (btcdRV64Barrier + BitVec.ofNat 64 k) = 0 :=
    (loaded l (seg := .field btcdRV64Barrier 0) (field_mem (by simp [fields])) k lt).trans
      (by simp [EngineWitness.Segment.field])
  have first : c.start btcdRV64Barrier = 0 := byte 0 (by decide)
  simp [readLE, first, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

/-- The processor has no vector unit. -/
theorem scalar (l : c.Fits) : c.start Execute.vectorFlag = 0 := by
  refine Eq.trans (congrArg c.start (BitVec.add_zero _).symm) ?_
  exact loaded l (seg := .image Execute.vectorFlag #[0]) (field_mem (by simp [fields])) 0
    Nat.one_pos

/-- The record of an opcode is an input. -/
private theorem record_given (op : UInt8) :
    Span given (Tokenizer.record btcdRV64OpcodesBase op) 32 := by
  have few := op.toNat_lt
  have whole : Span given btcdRV64OpcodesBase (256 * 32) := Low.held (by unfold Low; decide)
  have part := whole.field (op.toNat * 32) 32 (by omega)
  rwa [show btcdRV64OpcodesBase + BitVec.ofNat 64 (op.toNat * 32) =
    Tokenizer.record btcdRV64OpcodesBase op by
      refine congrArg (btcdRV64OpcodesBase + ·) (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
      change _ = op.toNat % 2 ^ 64 * 32 % 2 ^ 64
      omega] at part

/-- The code of the double hash. -/
theorem hash_sub : ∀ t ∈ Digest.codeParts, t ∈ code := by
  simp only [Digest.codeParts, HashDriver.texts, Wire.closureTexts, Wire.encodeTexts,
    Wire.tagTexts, Wire.borrowTexts, Wire.deferTexts, Wire.texts,
    List.cons_append, List.nil_append]
  find_symbols code

/-- The example memory holds the code and the tables of the loop. -/
theorem loop_image (l : c.Fits) : LoopImage permissions given c.start where
  texts t mem := linked l (texts_sub t mem)
  types t mem := constant l (types_sub t mem)
  barrier := ⟨⟨by decide, readable_from (by decide) (by decide)⟩,
    Low.held (by unfold Low; decide), barrier_off l⟩
  scalar := ⟨readable_pos (by decide), by
    simpa using (Low.held (a := Execute.vectorFlag) (n := 1) (by unfold Low; decide)).2 0
      Nat.one_pos, scalar l⟩
  table := {
    lined := by decide
    read := fun op => (record_given op).mono fun _ => given_readable
    fixed := record_given
    value := fun op => ((tables l).2 op).1
    width := fun op => ((tables l).2 op).2.1 }
  records := Low.held (by unfold Low; decide)
  names := names_rv64 (rows l)
  slot := ⟨⟨by decide, readable_from (by decide) (by decide)⟩,
    Low.held (by unfold Low; decide), (tables l).1⟩
  hits := Low.held (by unfold Low; decide)
  live := tables l

/-- The double hash with its image in the example. -/
noncomputable def Scene.hashes (c : Scene) : Service :=
  Digest.linked arena.strict c.start 0x1000 32

/-- The image of the double hash is in the example. -/
theorem hash_image (l : c.Fits) {x : Word} (here : c.hashes.image x) :
    given x ∧ c.start x = c.hashes.bytes x := by
  have inside {t : Word × Array (BitVec 8)} (mem : t ∈ Digest.images)
      (hit : Pinned.within x t = true) : given x ∧ c.start x =
        t.2[x.toNat - t.1.toNat]?.getD 0 := by
    have hit := of_decide_eq_true hit
    have low := symbol_low (images_sub t mem)
    have at_ : t.1 + BitVec.ofNat 64 (x.toNat - t.1.toNat) = x := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have held := low.held.2 (x.toNat - t.1.toNat) (by omega)
    have byte := loaded l (symbol_mem (images_sub t mem)) (x.toNat - t.1.toNat)
      (show _ < t.2.size by omega)
    change c.start (t.1 + BitVec.ofNat 64 (x.toNat - t.1.toNat)) = _ at byte
    rw [at_] at held byte
    refine ⟨held, byte.trans ?_⟩
    change t.2[_]! = _
    rw [getElem!_def, Array.getElem?_eq_getElem (by omega)]
    rfl
  change given x ∧ c.start x = Pinned.lookup Digest.images c.start x
  unfold Pinned.lookup
  split
  · rename_i t found
    exact inside (List.mem_of_find?_eq_some found) (List.find?_some found)
  rename_i none
  refine ⟨?_, rfl⟩
  rcases here with pinned | cell
  · obtain ⟨t, mem, hit⟩ := List.any_eq_true.mp pinned
    exact absurd hit (List.find?_eq_none.mp none t mem)
  have span : Span given btcdRV64BinarySerializer 8 := Low.held (by unfold Low; decide)
  have := span.2 _ cell
  rwa [show btcdRV64BinarySerializer + BitVec.ofNat 64 (x - btcdRV64BinarySerializer).toNat = x by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this

/-- The double hash runs in the example. -/
theorem hash_covers {pool : Word → BitVec 8} : Digest.Covers permissions arena.strict
    (Digest.linked arena.strict pool 0x1000 32) 0x1000 32 :=
  Digest.linked_covers fun t mem => by
    obtain ⟨even, -, low⟩ := code_low t (hash_sub t mem)
    refine ⟨even, by omega, fun i hi => ?_⟩
    change (t.1 + BitVec.ofNat 64 i).toNat < 0x400000
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- A package of cryptographic functions that needs no stack, no heap and no
image. -/
def silent : Service where
  depth := 0
  fee := 0
  image _ := False
  bytes _ := 0

/-- What CheckSignature needs. The caller may give it a signature cache, whose two
methods need 264 bytes of stack. -/
noncomputable def signing : Service :=
  SigCache.service permissions (library arena) arena.strict 264 0 { silent with fee := 1 }

/-- It needs 400 bytes of stack below the frames of CheckSignature and verifySigCheck. -/
theorem signing_needs : signing.depth = 400 ∧ signing.fee = 1 := ⟨rfl, rfl⟩

/-- CheckSignature returns the verdict of the check, with a signature cache and without
one. -/
theorem signs : SigCache.Checks permissions (library arena) arena.strict signing :=
  SigCache.checks_held (Runtime.moves usable) Runtime.verifies fun _ room =>
    GoBump.strict_cached usable.1 room

/-- The tools of the segwit verifier. -/
theorem witness_services (l : c.Fits) : OpCheckSig.WitnessServices permissions (library arena)
    arena.strict signing given 0x1000 32 c.start where
  texts t mem := linked l (witness_sub t mem)
  types k := constant l (type_sub k)
  tables t mem := constant l (driver_sub t mem)
  makes := Runtime.makes usable
  sha := (Runtime.sha usable le_rfl).toShaCalls
  wire := (linkage l).wires usable (by decide) le_rfl
  checks := signs
  given := {
    code := linked l (by find_symbol code)
    image := fun _ here => here.elim
    barrier := ⟨readable_from (by decide) (by decide), Low.held (by unfold Low; decide),
      barrier_off l⟩ }

/-- The tools of the BIP143 hash. -/
theorem hash_tools (l : c.Fits) : SegwitHash.Tools permissions (library arena) arena.strict 0x1000
    32 given c.start where
  texts t mem := linked l (witness_sub t (by
    simp only [SegwitHash.texts, List.cons_append, List.nil_append, List.mem_cons] at mem
    simp only [OpCheckSig.witnessTexts, WitnessVerify.segwitTexts, List.mem_append, List.mem_cons]
    tauto))
  driver t mem := linked l (witness_sub t (by simp [OpCheckSig.witnessTexts, mem]))
  tables t mem := constant l (driver_sub t mem)
  types k := constant l (type_sub k)
  makes := Runtime.makes usable
  sha := (Runtime.sha usable le_rfl).toShaCalls
  wire := (linkage l).wires usable (by decide) le_rfl

/-- The tools of payToPubKeyHashScript. -/
theorem pay_tools (l : c.Fits) : WitnessKeyHash.PayTools permissions (library arena) arena.strict
    given c.start 0x1000 where
  code := linked l (by find_symbol code)
  objectJump := linked l (by find_symbol code)
  object := linked l (by find_symbol code)
  growJump := linked l (by find_symbol code)
  grow := linked l (by find_symbol code)
  moveJump := linked l (by find_symbol code)
  move := linked l (by find_symbol code)
  bufferJump := linked l (by find_symbol code)
  buffer := linked l (by find_symbol code)
  copyJump := linked l (by find_symbol code)
  copy := linked l (by find_symbol code)
  header := constant l (by find_symbol data)
  byte := constant l (by find_symbol data)
  makes := Runtime.header usable
  grows := Runtime.lengthens usable
  moves := Runtime.moves usable
  buffers := Runtime.buffers
  copies := Runtime.copies usable

/-- One library meets the contracts of the loop. -/
theorem loop_library {depth : Nat} :
    LoopLibrary permissions (library arena) arena.strict depth 32 :=
  Runtime.loop_services usable le_rfl (Runtime.services (V := silent) (E := silent) (k := 0) usable
    (by decide) (hash_covers (pool := fun _ => 0)) le_rfl
    (SigCache.checks_nil (fun _ _ _ h => h) Runtime.verifies)).1.hash

end BtcLean.Impl.ISA.RV64.Model
