import BtcLean.Impl.ISA.X86.CacheAsked
import BtcLean.Impl.ISA.X86.CacheEcdsaAnswered
import BtcLean.Impl.ISA.X86.CacheSchnorrAnswered

/-!
  # A run with the code of the signature cache on x86-64

  A proof about a caller uses the contracts of the two caching verifiers. Here
  the machine code of the verifiers takes the place of the contracts. The code
  looks the signature up in the table, and it stores the entry of a valid
  signature if the checker asks for it.

  At the start each entry comes from a valid signature in a log. An invalid
  signature is found in the table only if SHA-256 maps its bytes and different
  bytes from the log or from this run to the same digest, or if it maps them
  to zero. The premise `clear` excludes this for the signatures that the run
  checks.

  Checked claims:
  * `Served.cached`: the run ends as the caller expects.
  * At the end each entry comes from a valid signature in the log or in this
    run.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open BtcLean.Script.SignatureCache (Confused stores_ecdsa stores_schnorr)
open BtcLean.Secp256k1 (Point)
open CacheTables (Installed Serves)
open Core (CacheImports CacheTable)
open Core.SecpParse (Faithful)

variable {q p : Permissions} {H : Heap (Data q)} {outer low : Library} {blank : Memory}
  {s : State} {T : CacheTable} {I : CacheImports} {cache : SignatureCache}
  {log : List (List UInt8)} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {post : State → Prop}

/-- The code of the caching verifiers takes the place of their contracts. -/
theorem Served.cached
    (run : Served q (withVerifiers q H T.place cache outer) post (hidden T.regions blank s))
    (srv : Serves low p T) (behind : Behind q T.regions blank outer low) (other : Other outer)
    (heap : outer.Covers (heapLibrary H)) (secp : outer.Covers (secpLibrary q encode pair))
    (keys : outer.Covers (XOnly.library q encode)) (faithful : Faithful encode pair)
    (installed : Installed q p T I s.mem) (honest : T.Sound (cache.Stores (· ∈ log)) s.mem)
    (clear : ∀ t input, Visits (CheckedStep p) low s t → asked cache t = some input →
      ¬Confused (Reached p low cache log s) input) :
    Served p low (fun t => post (hidden T.regions blank t) ∧ Installed q p T I t.mem ∧
      T.Sound (cache.Stores (Reached p low cache log s)) t.mem) s := by
  refine (ISA.Served.link (view := hidden T.regions blank) (keep := fun t =>
    (Installed q p T I t.mem ∧ T.Sound (cache.Stores (Reached p low cache log s)) t.mem) ∧
      Visits (CheckedStep p) low s t) run (fun u t one kept => ?_) (fun u ready kept => ?_)
    ⟨⟨installed, fun i lt => (honest i lt).mono fun _ => .inl⟩, .refl⟩).mono
      fun t done => ⟨done.1, done.2.1⟩
  · obtain ⟨⟨inst, sound⟩, seen⟩ := kept
    obtain ⟨v, step, view, same⟩ := one.unhide inst.blind inst.within
    exact ⟨v, step, view, inst.steady same sound, seen.tail (.inl step)⟩
  obtain ⟨⟨inst, sound⟩, seen⟩ := kept
  rcases ready with ready | ready | ready
  · obtain ⟨admitted, some, allowed⟩ := behind u ready
    refine .call admitted some fun t reply => .done ⟨⟨fun _ => (allowed t reply).1, fun both => ?_⟩,
      inst.steady (allowed t reply).2 sound, seen.tail (.inr ⟨admitted, reply⟩)⟩
    exact both.elim (fun one => absurd (ecdsa_pc one) (other _ ready).1)
      fun two => absurd (schnorr_pc two) (other _ ready).2
  · have at_ := ecdsa_pc ready
    obtain ⟨S, base, sp, checker, a, mine, k, key, digest, body, c⟩ := ready
    have r := inst.ecdsa c.request
    have named := asked_ecdsa c.operands.shape r
    obtain ⟨h, rfl⟩ : ∃ h : Hash256, h.bytes = digest :=
      ⟨⟨digest, by rw [← r.hashBytes]; simp [ShaReply.argument]⟩, rfl⟩
    have good := stores_ecdsa (h := h) (.inr ⟨u, seen, named⟩) r.valid (clear u _ seen named)
    refine (CacheVerifyEcdsa.answered srv behind heap secp faithful inst sound c good).visits.mono
      fun t done => ⟨⟨fun out => absurd at_ (other _ out).1, fun _ => ⟨fun _ => ?_, fun two => ?_⟩⟩,
        done.1.2, seen.trans done.2⟩
    · change EcdsaAnswer (ecdsaVerdict _) _ _
      rw [c.verdict]
      exact done.1.1
    · exact absurd (at_.symm.trans (schnorr_pc two)) (by decide)
  · have at_ := schnorr_pc ready
    obtain ⟨sp, this, data, pub, hash, digest, key, sig, c, b, size⟩ := ready
    have r := inst.schnorr c
    have named := asked_schnorr size r
    obtain ⟨h, rfl⟩ : ∃ h : Hash256, h.bytes = digest :=
      ⟨⟨digest, by rw [← r.hashBytes]; simp [ShaReply.argument]⟩, rfl⟩
    have long : key.length = 32 := by rw [← r.keyBytes]; simp [ShaReply.argument]
    have good := stores_schnorr (h := h) (.inr ⟨u, seen, named⟩) long (clear u _ seen named)
    refine (CacheVerifySchnorr.answered srv behind keys faithful inst sound c b size
      good).visits.mono fun t done => ⟨⟨fun out => absurd at_ (other _ out).2,
        fun _ => ⟨fun one => ?_, fun _ => ?_⟩⟩, done.1.2, seen.trans done.2⟩
    · exact absurd ((ecdsa_pc one).symm.trans at_) (by decide)
    · have same : (hidden T.regions blank u).regs 4 - 104#64 = sp := by
        rw [c.top, BitVec.add_sub_cancel]
      change CacheVerifySchnorr.Answer _ _ _ (CacheVerifySchnorr.schnorrVerdict _) _
      rw [c.verdict size, same]
      exact done.1.1

end BtcLean.Impl.ISA.X86.CheckSig
