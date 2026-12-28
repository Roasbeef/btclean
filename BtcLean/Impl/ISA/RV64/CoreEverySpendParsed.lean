import BtcLean.Impl.ISA.RV64.CoreEverySpendHashed
import BtcLean.Impl.ISA.RV64.CoreParsedRun
import BtcLean.Impl.ISA.RV64.CoreParsersLoaded

/-!
  # Every spend on RV64 with the linked parsers of libsecp256k1

  The caller's memory also has the four parsers of libsecp256k1 that
  VerifyScript calls. They run from the linked code, as the hash functions do.
  The public key and signature objects are then the ones that this code writes.

  Checked claims:
  * `faithful_linked`: equal bytes of these objects mean equal values.
  * `served_parsed_cached`: for every spend in this memory the call returns the
    judgment of the checker and stores the code of the reference error. The
    checker may have a signature cache. The library has no contract for the
    public key parser, the parser of x-only keys, the compact signature parser
    or the normalization of a signature.
  * `served_parsed`: without a signature cache this is the judgment of
    `scriptCheck`.
  * `exists_parsed_cached`, `exists_parsed`: there are outside functions for
    which this holds.

  Limit: the memory has room for the sizes in `LoadedInput` and `SpentLimits`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.Secp (secpSig argument_secpSig)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Point fieldPrime groupOrder)
open CoreSecp (secpPoint)
open CoreSpend (Data)
open Wide

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {H : Heap (Data permissions)} {F : Flight H} {lib : Library}
  {seen : Option SignatureCache}

/-- Some memory holds 64 given bytes at address 0. -/
private theorem holding (l : List UInt8) (size : l.length = 64) :
    ∃ m : Btcd.RiscV.Memory, ShaReply.argument m 0 64 = l := by
  refine ⟨fun w => (l.getD w.toNat 0).toBitVec, ?_⟩
  have length : (ShaReply.argument (fun w => (l.getD w.toNat 0).toBitVec) 0 64).length = 64 :=
    List.length_ofFn ..
  refine List.ext_getElem (length.trans size.symm) fun k lt small => ?_
  have place : ((0 : Btcd.RiscV.Word) + BitVec.ofNat 64 k).toNat = k := by
    change (0#64 + BitVec.ofNat 64 k).toNat = k
    rw [BitVec.zero_add, BitVec.toNat_ofNat]
    omega
  refine (List.getElem_ofFn ..).trans ?_
  dsimp only
  rw [place, UInt8.ofBitVec_toBitVec, List.getD_eq_getElem _ _ small]

/-- Equal signature objects have equal scalars. -/
private theorem secpSig_eq {a b x y : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (same : (secpSig a b).toList = (secpSig x y).toList) :
    a = x ∧ b = y := by
  obtain ⟨m, read⟩ := holding (secpSig a b).toList (by simp)
  have first := (argument_secpSig ha hb).mp read
  have second := (argument_secpSig hx hy).mp (read.trans same)
  exact ⟨first.1.symm.trans second.1, first.2.symm.trans second.2⟩

/-- The objects of the linked code are unambiguous. -/
theorem faithful_linked : Faithful secpPoint secpSig := by
  have prime : fieldPrime < 2 ^ 256 := by decide
  have order : groupOrder < 2 ^ 256 := by decide
  have pos : 0 < 2 ^ 256 := by decide
  have bad : ¬(Point.affine 0 0).OnCurve := by decide
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro p q hp hq same
    cases p <;> cases q
    · rfl
    · obtain ⟨a, b⟩ := secpSig_eq pos pos (hq.1.trans prime) (hq.2.1.trans prime) same
      rw [← a, ← b] at hq
      exact (bad hq).elim
    · obtain ⟨a, b⟩ := secpSig_eq (hp.1.trans prime) (hp.2.1.trans prime) pos pos same
      rw [a, b] at hp
      exact (bad hp).elim
    · obtain ⟨a, b⟩ := secpSig_eq (hp.1.trans prime) (hp.2.1.trans prime) (hq.1.trans prime)
        (hq.2.1.trans prime) same
      rw [a, b]
  · exact fun _ _ _ _ ha hb hx hy => secpSig_eq (ha.trans order) (hb.trans order)
      (hx.trans order) (hy.trans order)

/-- Every spend with the linked hash functions and parsers, with any allocator
that does not hand out the caller's memory. -/
theorem served_parsed_cached
    (h : Unparsed permissions H F lib seat (seen.map (·.known)))
    (held : Reserved H (cachedCaller seen flags coins i tx input coin).mem)
    (room : H.room (cachedCaller seen flags coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    Leads permissions lib (cachedCaller seen flags coins i tx input coin)
      (JudgedBy seen flags coins i tx input coin) :=
  h.parsed (hash_program spent.small) (parsers_loaded spent.small)
    fun _ raise functions keys lookup =>
      served_every_cached raise functions keys faithful_linked (looksUp_iff.mpr lookup) held room
        spent outputs needs

/-- The same for a checker without a signature cache. -/
theorem served_parsed (h : Unparsed permissions H F lib seat none)
    (held : Reserved H (tapCaller flags coins i tx input coin).mem)
    (room : H.room (tapCaller flags coins i tx input coin).mem
      (0 + everyRequests flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    Leads permissions lib (tapCaller flags coins i tx input coin)
      (Judged flags coins i tx input coin) :=
  (served_parsed_cached (seen := none) h held room spent outputs needs).mono
    fun _ => .of_none

/-- For every spend and every signature cache there are outside functions that
meet the remaining contracts, and with them the call returns the judgment. -/
theorem exists_parsed_cached (seen : Option SignatureCache)
    (spent : LoadedInput coins i tx input coin) (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      Unparsed permissions H F lib seat (seen.map (·.known)) ∧
      Leads permissions lib (cachedCaller seen flags coins i tx input coin)
        (JudgedBy seen flags coins i tx input coin) := by
  obtain ⟨H, F, lib, raise, functions, cover, lookup, held, room⟩ :=
    outsideTaproot (cachedCaller seen flags coins i tx input coin).mem secpPoint secpSig seen
  have all := Assumed.extend raise functions cover (looksUp_iff.mp lookup)
    fun _ mem => absurd mem List.not_mem_nil
  exact ⟨H, F, _, all.unparsed, served_parsed_cached all.unparsed held
    (room _ (everyRequests_le spent)) spent outputs needs⟩

/-- The same for a checker without a signature cache. -/
theorem exists_parsed (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (needs : flags.witness = true → flags.p2sh = true) :
    ∃ (H : Heap (Data permissions)) (F : Flight H) (lib : Library),
      Unparsed permissions H F lib seat none ∧
      Leads permissions lib (tapCaller flags coins i tx input coin)
        (Judged flags coins i tx input coin) := by
  obtain ⟨H, F, lib, all, served⟩ :=
    exists_parsed_cached (flags := flags) none spent outputs needs
  exact ⟨H, F, lib, all, served.mono fun _ => .of_none⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
