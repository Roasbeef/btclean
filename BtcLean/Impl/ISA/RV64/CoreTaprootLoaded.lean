import BtcLean.Impl.ISA.Core.TaprootInput
import BtcLean.Impl.ISA.RV64.CoreTaprootAgree
import BtcLean.Impl.ISA.RV64.CoreTaprootLoadedCall
import BtcLean.Impl.ISA.RV64.CoreTaprootOutside
import BtcLean.Impl.ISA.RV64.CoreWitnessLoaded

/-!
  # P2TR on RV64 in one concrete memory

  The caller is the fixed program image with the transaction, all spent
  outputs, the prepared hashes, both scripts, the whole witness and the
  registers of the call. No condition on the machine state remains.

  Checked claims:
  * `served_taproot`: for every P2TR spend whose tapscript makes no number too
    long, the call returns the judgment of `scriptCheck` and stores the code of
    the reference error.
  * `exists_taproot`: for every such spend there are outside functions for
    which this holds. So the conditions of the Taproot theorems can be met
    together.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Memory State)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.WitnessLoader (TaprootInput checkerAt rowsOf rowsOf_bytes rowsOf_length)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Spend (TapNumbers inputSpend)
open BtcLean.Secp256k1 (Point)
open CoreEval (tapscriptNeed)
open CoreSpend (Data)

variable {flags : Script.Flags} {coins : List Coin} {i n : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {program : List UInt8} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {H : Heap (Data permissions)} {lib : Library}

/-- The caller is about to check input `i` of the transaction. Its memory has
the spent outputs of all inputs. -/
def tapCaller (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) : State :=
  witnessStart flags (revealed (inputSpend coins i tx) coin (tx.inputWitness i))
    input.scriptSig.code.val coin.output.scriptPubKey.code.val (tx.inputWitness i)

/-- The storage requests of a P2TR spend with an unlocking script of `n`
tokens and a witness of `items` items. A tapscript of 32768 bytes has room. -/
def tapRequests (n items : Nat) : Nat :=
  scriptRequests (tapscriptNeed 402 32768 + items + 1) (24 * 2) n (24 * n)

/-- P2TR, with any allocator that does not hand out the caller's memory. -/
theorem served_taproot (functions : Outside permissions H lib encode pair)
    (cover : lib.Covers (XOnly.library permissions encode)) (faithful : Faithful encode pair)
    (held : Reserved H (tapCaller flags coins i tx input coin).mem)
    (room : H.room (tapCaller flags coins i tx input coin).mem
      (0 + tapRequests n (tx.inputWitness i).length))
    (spent : TaprootInput coins i tx input coin program n) (few : n ≤ 1000)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (numbers : TapNumbers flags (inputSpend coins i tx) (tx.inputWitness i) program) :
    Served permissions lib (Judged flags coins i tx input coin)
      (tapCaller flags coins i tx input coin) := by
  have h := revealedPrepared (ctx := inputSpend coins i tx) (coin := coin)
    (empty := (tx.inputWitness i).isEmpty) (sig := input.scriptSig.code.val) spent.small
    spent.outputs spent.witness spent.index
  have keep := revealedKeeps (ctx := inputSpend coins i tx) (coin := coin)
    (empty := (tx.inputWitness i).isEmpty) (sig := input.scriptSig.code.val) spent.small
    spent.outputs spent.witness
  have out : (coins.map Coin.output)[i]? = some coin.output := by
    rw [List.getElem?_map, spent.spent]
    rfl
  exact agree_taproot_loop (services functions faithful held spent.small) functions.order cover
    (suppliedFixed functions spent.toLoadedInput h held) (witnessCode spent.small)
    (suppliedMain spent.small (suppliedSpending (ctx := inputSpend coins i tx) spent.small
      spent.limits spent.valid spent.amount spent.paid h keep held) held)
    (tapSpending (ctx := inputSpend coins i tx) spent.small spent.limits spent.outputs
      spent.witness (by simpa using spent.ordered) spent.selected out held) rfl
    (committing spent.small held) (tapCode spent.small held)
    (suppliedInput held h spent.witness) rowsOf_bytes p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (suppliedEntry held (by rwa [rowsOf_length])) spent.simple few spent.lock spent.size numbers
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value, done.status⟩

/-- Outside functions for every spend, with an allocator that grants up to
`2 ^ 24` requests. -/
theorem outsideTaproot (m : Memory) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) :
    ∃ (H : Heap (Data permissions)) (lib : Library), Outside permissions H lib encode pair ∧
      lib.Covers (XOnly.library permissions encode) ∧ Reserved H m ∧ ∀ k ≤ 2 ^ 24, H.room m k := by
  obtain ⟨lib, functions, cover⟩ := outside_taproot m arenaData (by decide) (by decide)
    (by decide) encode pair
  refine ⟨_, lib, functions, cover, arenaReserved m, fun k few => ?_⟩
  change k ≤ (SlotHeap.free m arena m).card
  rwa [SlotHeap.free_blank]

/-- For every P2TR spend whose tapscript makes no number too long there are
outside functions that meet their contracts, and with them the call returns
the judgment. -/
theorem exists_taproot (spent : TaprootInput coins i tx input coin program n) (few : n ≤ 1000)
    (p2sh : flags.p2sh = true) (on : flags.witness = true)
    (numbers : TapNumbers flags (inputSpend coins i tx) (tx.inputWitness i) program) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      lib.Covers (XOnly.library permissions pointBytes) ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (tapCaller flags coins i tx input coin) := by
  obtain ⟨H, lib, functions, cover, held, room⟩ :=
    outsideTaproot (tapCaller flags coins i tx input coin).mem pointBytes pairBytes
  have count := spent.witness.count
  exact ⟨H, lib, functions, cover, served_taproot functions cover faithful_example held
    (room _ (by unfold tapRequests scriptRequests tapscriptNeed; omega)) spent few p2sh on numbers⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
