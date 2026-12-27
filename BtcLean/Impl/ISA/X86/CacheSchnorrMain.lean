import BtcLean.Impl.ISA.Core.CacheSeat
import BtcLean.Impl.ISA.X86.CacheSchnorrSites
import BtcLean.Impl.ISA.X86.CacheEntryRequest

/-!
  # x86-64 ComputeEntrySchnorr

  Checked claims:
  * From its entry to its return the function computes the entry of a Schnorr
    signature.
  * It changes only the entry and its stack block.
-/

namespace BtcLean.Impl.ISA.X86.CacheSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core (cacheSalt cacheSalt_length)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open CacheEntry (append)
open CoreSha (library)
open CoreTap (slot)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {sp dst place hash data pub : Word} {s : State}
  {cache : SignatureCache} {digest key sig : List UInt8}

/-- The ranges of the frame that change after the prologue. -/
abbrev work : List (Word × Nat) := [below, (0#64, 104)]

/-- The signature hash, the key and the signature of a call. They lie outside
the stack block and apart from the place for the entry. -/
structure Operands (p : Permissions) (sp : Word) (s : State)
    (place dst hash data pub : Word) (digest key sig : List UInt8) : Prop where
  /-- RDI is the cache. The salted context is its second one. -/
  placeArg : s.regs 7 = place
  /-- RDX is the signature hash. -/
  hashArg : s.regs 2 = hash
  /-- RCX is the start of the signature. -/
  sigArg : s.regs 1 = data
  /-- R8 is its length. -/
  lenArg : s.regs 8 = word sig.length
  /-- R9 is the key. -/
  keyArg : s.regs 9 = pub
  /-- The signature hash is a caller range. -/
  hashArea : Foreign routine p sp hash 32
  /-- It does not overlap the entry. -/
  hashApart : DisjointRead dst 32 hash 32
  /-- Its bytes. -/
  hashBytes : argument s.mem hash 32#64 = digest
  /-- The signature is short. -/
  short : sig.length < 2 ^ 32
  /-- Its bytes are a caller range. -/
  sigArea : Foreign routine p sp data sig.length
  /-- They do not overlap the entry. -/
  sigApart : DisjointRead dst 32 data sig.length
  /-- They are the signature. -/
  sigBytes : argument s.mem data (word sig.length) = sig
  /-- The key is a caller range. -/
  keyArea : Foreign routine p sp pub 32
  /-- It does not overlap the entry. -/
  keyApart : DisjointRead dst 32 pub 32
  /-- Its bytes. -/
  keyBytes : argument s.mem pub 32#64 = key

/-- From its entry to its return, x86-64 ComputeEntrySchnorr computes the entry
of the signature. -/
theorem computeEntry
    (r : CacheEntry.Request routine (cacheSalt cache 0x53) (place + 104#64) p sp s dst)
    (o : Operands p sp s place dst hash data pub digest key sig) :
    Served p (library p)
      (CacheEntry.Reply routine sp s dst (cache.schnorrEntry digest key sig)) s := by
  have sigLen : (word sig.length).toNat = sig.length := by
    have := o.short
    rw [word, BitVec.toNat_ofNat]; omega
  have hashLen : digest.length = 32 := by rw [← o.hashBytes]; simp [argument]
  have keyLen : key.length = 32 := by rw [← o.keyBytes]; simp [argument]
  have saltLen := cacheSalt_length cache 0x53
  have env0 := r.env (by decide)
  obtain ⟨-, s1, path1, pc1, tls1, top1, kept1, a7, a6, a2, done, held, words⟩ :=
    enter (f := s.flags) (fs := s.fsBase) env0.text r.room r.top r.guard r.source o.placeArg
  rw [show (⟨here, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s from r.start.symm] at path1
  have in0 : Within routine [(0, 152)] := by decide
  have inside : Within routine work := by decide
  have listed : below ∈ work ∧ ((0#64, 104) : Word × Nat) ∈ work := by simp
  have env1 := env0.within done in0
  have w : Writer routine p sp 0#64 s1.mem (ranges dst sp work) :=
    (env1.writer inside (by simp) (by simp) (by decide) (by decide)).result r.write
  have old {a : Word} {n : Nat} (area : Foreign routine p sp a n) : Clear (spots sp [(0, 152)])
    a n := area.2.clear in0
  have bare : sp + 0#64 = sp := BitVec.add_zero sp
  have h1 := r.opened (os := work) (c := 0#64) done in0 (by rw [bare]; exact words)
    ⟨pc1, top1, kept1, tls1, path1.direction.trans r.direction, Changes.refl⟩
  refine .code path1 ?_
  refine append (a := hash) (len := 32#64) (back := 141#64) h1 w inside listed
    (hashSite h1.toPoint env1 (a7.trans bare.symm) (a6.trans o.hashArg) a2)
    o.hashArea o.hashApart ((done.argument (old o.hashArea)).trans o.hashBytes)
    (by rw [saltLen, hashLen]; decide) (by decide) fun s3 h3 c3 => ?_
  refine append (a := pub) (len := 32#64) (back := 157#64) h3 w inside listed
    (keySite h3.toPoint (w.env.after h3.mem w.own) c3 o.keyArg) o.keyArea o.keyApart
    ((done.argument (old o.keyArea)).trans o.keyBytes)
    (by rw [List.length_append, saltLen, hashLen, keyLen]; decide) (by decide) fun s4 h4 c4 => ?_
  refine append (a := data) (len := word sig.length) (back := 171#64) h4 w inside listed
    (sigSite h4.toPoint (w.env.after h4.mem w.own) c4 o.sigArg o.lenArg)
    (by rw [sigLen]; exact o.sigArea) (by rw [sigLen]; exact o.sigApart)
    ((done.argument (by rw [sigLen]; exact old o.sigArea)).trans o.sigBytes)
    (by have := o.short; simp only [List.length_append, saltLen, hashLen, keyLen]; omega)
    (by decide) fun s5 h5 c5 => ?_
  have away := r.dest.2.clear inside
  refine h5.finalize (dst := dst) (back := 182#64) w
    (finalSite h5.toPoint (w.env.after h5.mem w.own) c5 r.destArg) Changes.refl (ts := [])
    (by simp) (by simp [Clear]) List.mem_cons_self
    (away (sp + 0#64, 104) (List.mem_map.mpr ⟨_, listed.2, rfl⟩))
    (away (sp + below.1, below.2) (List.mem_map.mpr ⟨_, listed.1, rfl⟩)) (by decide)
    fun s6 h6 stored => ?_
  replace held := held.changes h6.mem (lo := 104#64) (n := 48)
    (slot r.dest _ _ (by decide) (by decide)) (by simp [saved])
  obtain ⟨-, v, path, site, mem⟩ := finish h6 (w.env.after h6.mem w.own) r.room held
    r.guard.1 (r.guarded done in0 inside h6.mem)
    (r.linked done h6.mem (by decide) (by decide)) r.link (by
      intro j mem no
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd (by decide) no)
  refine .code path (.done (r.close done in0 inside (mem ▸ h6.mem) ?_
    (by rw [mem]; exact stored)))
  rw [BitVec.add_assoc]
  exact site

end BtcLean.Impl.ISA.X86.CacheSchnorr
