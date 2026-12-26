import BtcLean.Impl.ISA.X86.EverySpendVerify
import BtcLean.Impl.ISA.X86.TapSpendLoaded
import BtcLean.Impl.ISA.X86.ThrowLoaded

/-!
  # Every spend on x86-64 in one concrete memory

  The caller is the one of `TapSpendLoaded`: the fixed program image with the
  transaction, all spent outputs, the prepared hashes, both scripts, the whole
  witness, the code of the Taproot rules and the exception tables. The scripts
  may use every opcode. No condition on the machine state remains.

  The storage functions use the arena of the permissions, `2 ^ 42` bytes from
  `2 ^ 41`. Each slot of 64 KiB has as much table space, so the allocator grants
  `2 ^ 25` requests.

  Checked claims:
  * `served_every`: for every spend in this memory the call returns the
    judgment of `scriptCheck` and stores the code of the reference error.
  * `outsideEvery`: there are outside functions with the exception runtime and
    the x-only library, and an allocator that grants `2 ^ 25` requests and does
    not hand out the caller's memory.
  * `exists_every`: so the conditions of `agree_every` can be met together, for
    every spend that fits in the memory.

  Limits: the witness of a spend before Taproot has at most 1101 items. The
  memory has room for the sizes in `LoadedInput` and `SpentLimits`.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Spend (TaprootLock inputSpend)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open Verify.SequencePool (permissions arenaStart arenaSize InArena)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {H : Heap (Data permissions)} {F : Flight H}
  {lib : Library} {blank : Memory}

/-- The storage functions use the arena of the permissions. -/
def tapArena : Word := BitVec.ofNat 64 arenaStart

/-- The program can read and write every byte of the arena. -/
theorem tapArenaData (j : Nat) (lt : j < 2 ^ 42) : Data permissions (tapArena + word j) := by
  have size : arenaSize = 2 ^ 42 := rfl
  have at_ : (tapArena + word j).toNat = arenaStart + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, show tapArena.toNat = arenaStart from rfl]
    simp only [arenaStart]
    omega
  have inside : InArena (tapArena + word j) := by
    simp only [InArena, at_]
    simp only [arenaStart] at size ⊢
    omega
  refine ⟨?_, .inr inside, .inr (.inr inside)⟩
  rw [at_]
  simp only [arenaStart]
  omega

/-- The arena lies above everything that the caller uses. -/
theorem tapArenaReserved (m : Memory) :
    Reserved (slotHeap (Data permissions) blank tapArena tapArenaData) m := by
  intro x low near
  have base : tapArena.toNat = 0x20000000000 := rfl
  rw [BitVec.toNat_sub, base] at near
  omega

/-- Outside functions with the exception runtime and the x-only library, and an
allocator that grants up to `2 ^ 25` requests. -/
theorem outsideEvery (m : Memory) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib encode pair ∧
      lib.Covers (XOnly.library permissions encode) ∧ Reserved H m ∧
      ∀ k ≤ 2 ^ 25, H.room m k := by
  obtain ⟨F, lib, raise, functions, cover⟩ := outside_taproot_every m tapArenaData (by decide)
    (by decide) (by decide) encode pair
  exact ⟨_, F, lib, raise, functions, cover, tapArenaReserved m,
    fun k few => SlotHeap.room_blank (few.trans (by decide))⟩

/-- Every spend, with any allocator that does not hand out the caller's
memory. -/
theorem served_every (raise : lib.Covers (throwLibrary H F))
    (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags f coins i tx input coin).mem)
    (room : H.room (tapCaller flags f coins i tx input coin).mem
      (0 + everyRequests input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true)
    (few : ¬(flags.witness = true ∧ TaprootLock flags coin.output.scriptPubKey.code.val) →
      (tx.inputWitness i).length ≤ 1101) :
    Served permissions lib (Judged flags coins i tx input coin)
      (tapCaller flags f coins i tx input coin) := by
  have out : (coins.map Coin.output)[i]? = some coin.output := by
    rw [List.getElem?_map, spent.spent]
    rfl
  exact agree_every ⟨F, throwing raise spent.small held⟩
    (services functions faithful held spent.small) (tapFixed functions spent outputs held)
    (revealedCode spent.small outputs spent.witness) (tapMain spent outputs held)
    (tapWitness spent outputs held) needs
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩ (tapEntry spent held room) few
    (fun _ _ _ _ => ⟨tapPlaces (inputSpend coins i tx), input, coin.output,
      { cover := cover
        same := rfl
        spend := tapSpending (ctx := inputSpend coins i tx) spent.small spent.limits outputs
          spent.witness (by simpa using spent.ordered) spent.selected out held
        tools := committing spent.small held
        linked := tapLinked spent.small }⟩)
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value.trans (by split_ifs <;> rfl),
      done.status⟩

/-- For every spend there are outside functions that meet their contracts, and
with them the call returns the judgment. -/
theorem exists_every (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true)
    (few : ¬(flags.witness = true ∧ TaprootLock flags coin.output.scriptPubKey.code.val) →
      (tx.inputWitness i).length ≤ 1101) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      lib.Covers (throwLibrary H F) ∧ Outside permissions H lib pointBytes pairBytes ∧
      lib.Covers (XOnly.library permissions pointBytes) ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (tapCaller flags f coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, held, room⟩ :=
    outsideEvery (tapCaller flags f coins i tx input coin).mem pointBytes pairBytes
  refine ⟨H, F, lib, raise, functions, cover, served_every raise functions cover faithful_example
    held (room _ ?_) spent outputs needs few⟩
  have count := spent.witness.count
  have small := spent.small
  have short := spent.short
  have last : Witness.scriptLength (tx.inputWitness i) ≤ 32736 := by
    unfold Witness.scriptLength
    cases found : (tx.inputWitness i).getLast? with
    | none => exact Nat.zero_le _
    | some item => exact spent.witness.each item (List.mem_of_getLast? found)
  unfold everyRequests earlyRequests legacyRequests programRequests taprootRequests runRequests
    CoreTaproot.requests Interpreter.tapscriptNeed Witness.requests
  omega

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
