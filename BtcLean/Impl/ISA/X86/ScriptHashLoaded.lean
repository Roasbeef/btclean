import BtcLean.Impl.ISA.Spend.ScriptHashInput
import BtcLean.Impl.ISA.X86.ScriptHashAgree
import BtcLean.Impl.ISA.X86.ScriptHashLoadedSpend
import BtcLean.Impl.ISA.X86.ScriptHashOutside

/-!
  # P2SH on x86-64 in one concrete memory

  The theorems on P2SH ask for a caller that meets a list of conditions. Here
  the caller is a fixed program image with the transaction, both scripts and
  the registers of the call. No condition on the machine state remains.

  Checked claims:
  * For every P2SH spend around P2PK or P2PKH the call returns the judgment
    of `scriptCheck` and stores the code of the reference error.
  * There are outside functions for which this holds, so the conditions on
    them can be met.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Spend (DataPushes inputSpend KeyScript ScriptHashInput)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (CheckContext SignatureCache Token cachedCheck cachedCheck_none inputCheck
  payToPubKeyHashScript scriptCheck verifyScript verifyScriptBy verifyScript_eq_verifyScriptBy)
open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open Verify.SequencePool (permissions arenaStart arenaSize InArena)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {signature key redeem : Token} {hash inner : List UInt8}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {lib : Library} {blank : Memory}

/-- The caller is about to check input `i` of the transaction. -/
def caller (flags : Script.Flags) (f : Flags) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) :
    State :=
  start flags f (carried (Core.Legacy.image tx.body i coin)) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i)

/-- VerifyScript has returned to the caller. The low byte of RAX, which holds
a Boolean, is the judgment of the input by a checker with the signature cache
`seen`, and the status word is the code of the reference error. -/
def JudgedBy (seen : Option SignatureCache) (flags : Script.Flags) (coins : List Coin) (i : Nat)
    (tx : Tx) (input : TxIn) (coin : Coin) (v : State) : Prop :=
  v.pc = 0x5000 ∧ v.regs 4 = 0x28010 ∧
    (v.regs 0).truncate 8 = (if cachedCheck seen flags coins i tx then 1#8 else 0#8) ∧
    readLE v.mem 0x28100 4 = spendStatus (verifyScriptBy flags (inputCheck seen coins i tx)
      input.scriptSig.code.val coin.output.scriptPubKey.code.val (tx.inputWitness i))

/-- The same for a checker without a cache. The judgment is that of the
consensus rule. -/
def Judged (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) (v : State) : Prop :=
  v.pc = 0x5000 ∧ v.regs 4 = 0x28010 ∧
    (v.regs 0).truncate 8 = (if scriptCheck flags coins i tx then 1#8 else 0#8) ∧
    readLE v.mem 0x28100 4 = spendStatus (verifyScript flags (inputSpend coins i tx)
      input.scriptSig.code.val coin.output.scriptPubKey.code.val (tx.inputWitness i))

/-- Without a cache the two judgments are the same. -/
theorem Judged.of_none {v : State} (h : JudgedBy none flags coins i tx input coin v) :
    Judged flags coins i tx input coin v := by
  unfold JudgedBy at h
  rw [cachedCheck_none] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans ?_⟩
  rw [verifyScript_eq_verifyScriptBy, CheckContext.spendChecker_plain rfl]

/-- The storage functions use the arena of the permissions, 110 TiB of the
address space. The program has nothing in this range. -/
def arena : Word := BitVec.ofNat 64 arenaStart

/-- The program can read and write every byte of the arena. -/
theorem arenaData (j : Nat) (lt : j < 0x6E0000000000) : Data permissions (arena + word j) := by
  have size : arenaSize = 0x6E0000000000 := rfl
  have at_ : (arena + word j).toNat = arenaStart + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, show arena.toNat = arenaStart from rfl]
    simp only [arenaStart]
    omega
  have inside : InArena (arena + word j) := by
    simp only [InArena, at_]
    simp only [arenaStart] at size ⊢
    omega
  refine ⟨?_, .inr inside, .inr (.inr inside)⟩
  rw [at_]
  simp only [arenaStart]
  omega

/-- The arena lies above everything that the caller uses. -/
theorem arenaReserved (m : Memory) :
    Reserved (slotHeap (Data permissions) blank arena arenaData) m := by
  intro x low near
  have base : arena.toNat = 0x20000000000 := rfl
  rw [BitVec.toNat_sub, base] at near
  omega

/-- Outside functions with an allocator that grants up to
1,700,000,000 requests. -/
theorem outside (m : Memory) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) :
    ∃ (H : Heap (Data permissions)) (lib : Library), Outside permissions H lib encode pair ∧
      Reserved H m ∧ ∀ k ≤ 1700000000, H.room m k := by
  obtain ⟨lib, functions⟩ := outside_exists m arenaData (by decide) (by decide) (by decide)
    encode pair
  refine ⟨_, lib, functions, arenaReserved m, fun k few => ?_⟩
  exact SlotHeap.room_blank (few.trans (by decide))

/-- P2SH around P2PK, with any allocator that does not hand out the caller's
memory. -/
theorem served_scriptHashPubKey (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair) (held : Reserved H (caller flags f i tx input coin).mem)
    (room : H.room (caller flags f i tx input coin).mem (0 + verifyRequests 2 2))
    (spent : ScriptHashInput coins i tx input coin hash) (p2sh : flags.p2sh = true)
    (unlock : DataPushes input.scriptSig.code.val [signature, redeem])
    (lock : KeyScript redeem.data key) :
    Served permissions lib (Judged flags coins i tx input coin)
      (caller flags f i tx input coin) := by
  have short := unlock.length_le.trans (by simp : _ ≤ 1048576)
  exact agree_scriptHashPubKey (services functions faithful held spent.small)
    (fixed (flags := flags) functions.heap held short spent.small)
    (spend (ctx := inputCheck none coins i tx) spent.small spent.limits spent.valid spent.amount
      held) p2sh ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (entry held room spent.small) unlock spent.lock spent.size lock
    fun v done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

/-- P2SH around P2PKH. -/
theorem served_scriptHashKeyHash (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair) (held : Reserved H (caller flags f i tx input coin).mem)
    (room : H.room (caller flags f i tx input coin).mem (0 + verifyRequests 3 5))
    (spent : ScriptHashInput coins i tx input coin hash) (p2sh : flags.p2sh = true)
    (unlock : DataPushes input.scriptSig.code.val [signature, key, redeem])
    (lock : redeem.data = payToPubKeyHashScript inner) (width : inner.length = 20) :
    Served permissions lib (Judged flags coins i tx input coin)
      (caller flags f i tx input coin) := by
  have short := unlock.length_le.trans (by simp : _ ≤ 1048576)
  exact agree_scriptHashKeyHash (services functions faithful held spent.small)
    (fixed (flags := flags) functions.heap held short spent.small)
    (spend (ctx := inputCheck none coins i tx) spent.small spent.limits spent.valid spent.amount
      held) p2sh ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (entry held room spent.small) unlock spent.lock spent.size lock width
    fun v done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

/-- For every P2SH spend around P2PK there are outside functions that meet
their contracts, and with them the call returns the judgment. -/
theorem exists_scriptHashPubKey (spent : ScriptHashInput coins i tx input coin hash)
    (p2sh : flags.p2sh = true) (unlock : DataPushes input.scriptSig.code.val [signature, redeem])
    (lock : KeyScript redeem.data key) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (caller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (caller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_scriptHashPubKey functions faithful_example held
    (room _ (by decide)) spent p2sh unlock lock⟩

/-- The same for P2SH around P2PKH. -/
theorem exists_scriptHashKeyHash (spent : ScriptHashInput coins i tx input coin hash)
    (p2sh : flags.p2sh = true)
    (unlock : DataPushes input.scriptSig.code.val [signature, key, redeem])
    (lock : redeem.data = payToPubKeyHashScript inner) (width : inner.length = 20) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (caller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (caller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_scriptHashKeyHash functions faithful_example held
    (room _ (by decide)) spent p2sh unlock lock width⟩

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
