import BtcLean.Impl.ISA.Core.CacheSeat
import BtcLean.Impl.ISA.RV64.CacheEcdsaSites
import BtcLean.Impl.ISA.RV64.CacheEntryRequest

/-!
  # RV64 ComputeEntryECDSA

  Checked claims:
  * From its entry to its return the function computes the entry of an ECDSA
    signature.
  * It changes only the entry and its stack block.
-/

namespace BtcLean.Impl.ISA.RV64.CacheEcdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Core (announced announced_byte announced_size cacheSalt cacheSalt_input
  cacheSalt_length)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache hasKeyLength)
open CacheEntry (append clear slots_clear)
open CoreSha (library)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell dst place hash vec data pub : Word} {s : State}
  {cache : SignatureCache} {digest key sig : List UInt8}

/-- The ranges of the frame that change after the prologue. -/
abbrev work : List (Word × Nat) := [below, (0#64, 104)]

/-- The signature hash, the key and the signature of a call. They lie outside
the stack block and apart from the place for the entry. -/
structure Operands (p : Permissions) (sp : Word) (s : State)
    (place dst hash vec data pub : Word)
    (digest key sig : List UInt8) : Prop where
  /-- A0 is the salted context. -/
  placeArg : s.regs 10 = place
  /-- A2 is the signature hash. -/
  hashArg : s.regs 12 = hash
  /-- A3 is the vector of the signature. -/
  vecArg : s.regs 13 = vec
  /-- A4 is the key. -/
  keyArg : s.regs 14 = pub
  /-- The signature hash is a caller range. -/
  hashArea : Foreign routine p sp hash 32
  /-- It does not overlap the entry. -/
  hashApart : DisjointRead dst 32 hash 32
  /-- Its bytes. -/
  hashBytes : argument s.mem hash 32#64 = digest
  /-- The vector is a caller range. -/
  vecArea : Foreign routine p sp vec 16
  /-- It is aligned. -/
  vecEven : vec.toNat % 8 = 0
  /-- It does not overlap the entry. -/
  vecApart : DisjointRead dst 32 vec 16
  /-- The start of the signature. -/
  first : readLE s.mem vec 8 = data
  /-- The end of the signature. -/
  last : readLE s.mem (vec + 8#64) 8 = data + word sig.length
  /-- The signature is short. -/
  short : sig.length < 2 ^ 32
  /-- Its bytes are a caller range. -/
  sigArea : Foreign routine p sp data sig.length
  /-- They do not overlap the entry. -/
  sigApart : DisjointRead dst 32 data sig.length
  /-- They are the signature. -/
  sigBytes : argument s.mem data (word sig.length) = sig
  /-- The key has the length that its first byte announces. -/
  valid : hasKeyLength key = true
  /-- The key is a caller range. -/
  keyArea : Foreign routine p sp pub key.length
  /-- It does not overlap the entry. -/
  keyApart : DisjointRead dst 32 pub key.length
  /-- Its bytes. -/
  keyBytes : argument s.mem pub (word key.length) = key

/-- From its entry to its return, RV64 ComputeEntryECDSA computes the entry of
the signature. -/
theorem computeEntry
    (r : CacheEntry.Request routine (cacheSalt cache 0x45) place p sp cell s dst)
    (o : Operands p sp s place dst hash vec data pub digest key sig) :
    Served p (library p)
      (CacheEntry.Reply routine sp s dst (cache.ecdsaEntry digest key sig)) s := by
  obtain ⟨tag, rest, head, shape⟩ := announced o.valid
  have size := announced_size o.valid
  have keyLen : (word key.length).toNat = key.length := by
    rw [word, BitVec.toNat_ofNat]; omega
  have sigLen : (word sig.length).toNat = sig.length := by
    have := o.short
    rw [word, BitVec.toNat_ofNat]; omega
  have hashLen : digest.length = 32 := by rw [← o.hashBytes]; simp [argument]
  have saltLen := cacheSalt_length cache 0x45
  obtain ⟨s1, path1, pc1, mem1, top1, kept1, args⟩ :=
    enter r.env r.top r.got r.gotEntry r.guard r.round
  rw [← r.start] at path1
  have in0 : Within routine [(0#64, 160)] := by decide
  have inside : Within routine work := by decide
  have listed : below ∈ work ∧ ((0#64, 104) : Word × Nat) ∈ work := by simp
  have done := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have held := framed_kept s.mem sp (readLE s.mem cell 8) s.regs
  rw [← mem1] at done held
  have env1 := r.env.within done in0
  have w : Writer routine p sp 0#64 s1.mem (ranges dst sp work) :=
    (env1.writer inside (by simp) (by simp) (by decide) (by decide) (by decide)).result r.write
  have old {a : Word} {n : Nat} (area : Foreign routine p sp a n) : Clear (spots sp [(0#64, 160)])
    a n := area.2.clear in0
  have pt1 : Point routine sp s1.mem [] (early s.regs cell) 34#64 s1 :=
    ⟨pc1, top1, kept1, Changes.refl⟩
  obtain ⟨a0, a1, a2, a3, a5⟩ := args
  obtain ⟨s2, path2, call2, b1, b2⟩ := copySite pt1 env1 r.source r.even
    ⟨a0, a1, a2, a3, a5.trans o.placeArg⟩
  have h2 := r.opened done in0 listed.2 call2
  refine .code (path1.trans path2) ?_
  refine append (a := hash) (len := 32#64) (back := 104#64) h2 w inside listed
    ⟨s2, .refl, ⟨call2.pc, rfl, call2.top, call2.link, call2.obj, call2.kept⟩,
      b1.trans o.hashArg, b2⟩
    o.hashArea o.hashApart ((done.argument (old o.hashArea)).trans o.hashBytes)
    (by rw [saltLen, hashLen]; decide) (by decide) fun s3 h3 c3 => ?_
  have oldKey : argument s1.mem pub (word key.length) = key :=
    (done.argument (by rw [keyLen]; exact old o.keyArea)).trans o.keyBytes
  have keyByte : readLE s3.mem pub 1 = tag.toBitVec.zeroExtend 64 := by
    refine Eq.trans (h3.mem.read ?_) (announced_byte oldKey head)
    exact clear (o.keyArea.head 1 (by omega)) (by simpa using o.keyApart.field 0 1 (by omega))
      inside
  refine append (a := pub) (len := word key.length) (back := 150#64) h3 w inside listed
    (keySite h3.toPoint (w.env.after h3.mem w.own) c3 o.keyArg (o.keyArea.head 1 (by omega)).1
      keyByte shape)
    (by rw [keyLen]; exact o.keyArea) (by rw [keyLen]; exact o.keyApart) oldKey
    (by rw [List.length_append, saltLen, hashLen]; omega) (by decide) fun s4 h4 c4 => ?_
  have vecWord (i : Nat) (fit : i + 8 ≤ 16) : readLE s4.mem (vec + BitVec.ofNat 64 i) 8 =
      readLE s.mem (vec + BitVec.ofNat 64 i) 8 :=
    (h4.mem.read (clear (o.vecArea.field i 8 fit) (o.vecApart.field i 8 fit) inside)).trans
      (done.read (old (o.vecArea.field i 8 fit)))
  refine append (a := data) (len := word sig.length) (back := 164#64) h4 w inside listed
    (sigSite h4.toPoint (w.env.after h4.mem w.own) c4 o.vecArg o.vecEven o.vecArea.1
      (by simpa using (vecWord 0 (by decide)).trans (by simpa using o.first))
      ((vecWord 8 (by decide)).trans o.last))
    (by rw [sigLen]; exact o.sigArea) (by rw [sigLen]; exact o.sigApart)
    ((done.argument (by rw [sigLen]; exact old o.sigArea)).trans o.sigBytes)
    (by have := o.short; simp only [List.length_append, saltLen, hashLen]; omega) (by decide)
    fun s5 h5 c5 => ?_
  have away := r.dest.2.clear inside
  refine h5.finalize (dst := dst) (back := 174#64) w
    (finalSite h5.toPoint (w.env.after h5.mem w.own) c5 r.destArg) Changes.refl (ts := [])
    (by simp) (by simp [Clear]) List.mem_cons_self
    (away (sp + 0#64, 104) (List.mem_map.mpr ⟨_, listed.2, rfl⟩))
    (away (sp + below.1, below.2) (List.mem_map.mpr ⟨_, listed.1, rfl⟩)) (by decide)
    fun s6 h6 stored => ?_
  replace held := held.after h6.mem (slots_clear r.dest (by decide) (by decide))
  obtain ⟨v, path, pc, mem, top, kept⟩ := finish h6 (w.env.after h6.mem w.own) held rfl
    ⟨r.round, r.guard.1⟩ (r.guarded done in0 inside h6.mem) r.link (by
      intro j _ no
      simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at no
      simp [live, no])
  exact .code path (.done (r.close done in0 inside (mem ▸ h6.mem) pc top kept
    (by rw [mem]; exact stored)))

end BtcLean.Impl.ISA.RV64.CacheEcdsa
