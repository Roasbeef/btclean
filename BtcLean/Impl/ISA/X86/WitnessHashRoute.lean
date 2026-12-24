import BtcLean.Impl.ISA.X86.WitnessHashModes
import BtcLean.Impl.ISA.X86.WitnessHashSingle
import BtcLean.Impl.ISA.X86.WitnessHashOperands
import BtcLean.Impl.ISA.X86.WitnessHashSeat
import BtcLean.Impl.ISA.X86.WitnessHashPrimed

/-!
  # The three hashes before the x86-64 BIP143 preimage

  The blocks between the cleared slots and the main constructor join
  on every hash type. The caller's cache supplies the three hashes over
  the whole transaction. That the cache holds them is a hypothesis
  here. Core computes them before the first signature check.

  Checked claims:
  * Each of the three slots holds the hash that BIP143 commits to for
    the hash type.
  * SINGLE without a matching output leaves the last slot zero.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open ShaReply (argument)
open CoreSha (Service library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs cache tx : Word} {m heap : Memory} {G : Nat → Word}
  {x : UInt32} {i : Nat} {body : TxBody} {off : Word} {t u : State} {a b c : List UInt8}
  {post : State → Prop}

/-- The facts that hold from the cleared slots to the constructor. -/
structure Route (p : Permissions) (sp : Word) (m : Memory) (G : Nat → Word) (cache tx : Word)
    (x : UInt32) (i : Nat) (body : TxBody) : Prop where
  /-- The mapped code and stack block. -/
  env : Env p sp m
  /-- RSP is at the bottom of the frame. -/
  top : G 4 = sp
  /-- RDX holds the cache. -/
  rdx : G 2 = cache
  /-- R12D holds the masked hash type. -/
  part : G 12 = partOf x
  /-- R14 holds the input index. -/
  index : G 14 = word i
  /-- R15 holds the transaction. -/
  holds : G 15 = tx
  /-- The full hash type is in its local slot. -/
  kind : (readLE m (sp + 44#64) 4).truncate 32 = x.toBitVec
  /-- The cache holds the hashes over the transaction. -/
  cached : Cached p sp m cache body
  /-- The transaction header is a caller range. -/
  header : Foreign p sp tx 56
  /-- The output vector has one 40-byte record for each output. -/
  gap : (readLE m (tx + 32#64) 8).toNat =
    (readLE m (tx + 24#64) 8).toNat + 40 * body.outputs.val.length
  /-- The output count is in the supported range. -/
  count : body.outputs.val.length ≤ 2 ^ 17
  /-- The index is a 32-bit value. -/
  small : i < 2 ^ 32

/-- The end of the selection: every slot is right, or SINGLE still has
to hash the output at the signed index. -/
def Chosen (sp fs : Word) (m : Memory) (G : Nat → Word) (body : TxBody) (i : Nat) (x : UInt32)
    (u : State) : Prop :=
  Seat sp fs m G rest (hashPrevouts (inputCommitments body) x)
      (hashSequence (inputCommitments body) x) (hashOutputs body.outputs.val i x) 1493#64 u ∨
    (isSingle x = true ∧ i < body.outputs.val.length) ∧
      Seat sp fs m G rest (hashPrevouts (inputCommitments body) x)
        (hashSequence (inputCommitments body) x) zeroHash 2254#64 u

/-- Two checked blocks in sequence. -/
private theorem andThen {P Q : State → Prop} (h : CheckedArrives p t P)
    (k : ∀ u, CheckedTrace p t u → P u → CheckedArrives p u Q) : CheckedArrives p t Q := by
  obtain ⟨user, u, path, hp⟩ := h
  obtain ⟨_, v, path', hq⟩ := k u path hp
  exact ⟨user, v, path.trans path', hq⟩

/-- The outputs block and its exit for a base type that covers all outputs. -/
theorem Route.last (r : Route p sp m G cache tx x i body)
    (full : (isSingle x || isNone x) = false)
    (h : Seat sp fs m G live (hashPrevouts (inputCommitments body) x)
      (hashSequence (inputCommitments body) x) zeroHash 1461#64 t) :
    CheckedArrives p t (Chosen sp fs m G body i x) := by
  have env := r.env.within h.mem (by decide)
  have cached := r.cached.after h.mem (by decide)
  refine andThen (outputsCopy h.pc ((h.live 4 (by decide)).trans r.top) env
    ((h.live 2 (by decide)).trans r.rdx) (cached.part 225 32 (by decide) (by decide)).1)
    fun u path hu => ?_
  obtain ⟨pc, tls, regs, mem⟩ := hu
  have user : u.pc.toNat < 2 ^ 47 := pc ▸ (by decide)
  refine ⟨user, u, .refl, .inl ⟨pc, fun j q => ?_, tls.trans h.tls,
    path.direction.trans h.direction, ?_, ?_⟩⟩
  · have : j ∈ live := (by decide : ∀ j ∈ rest, j ∈ live) j q
    exact (regs j this).trans (h.live j this)
  · rw [mem]
    exact h.mem.trans (hash_block (fetch_changes _ sp 240#64 _) (by decide))
  · rw [mem]
    have s := h.slots.third (fetch_changes _ sp 240#64 (cache + 225#64))
      (fetch_copy _ _ _)
    rw [cached.outputs] at s
    obtain ⟨one, two⟩ := Bool.or_eq_false_iff.mp full
    rw [hashOutputs, one, two]
    exact s

/-- The test for SINGLE and its exits. -/
theorem Route.partly (r : Route p sp m G cache tx x i body)
    (some : (isSingle x || isNone x) = true) (rax : t.regs 0 = baseOf x)
    (h : Seat sp fs m G live (hashPrevouts (inputCommitments body) x)
      (hashSequence (inputCommitments body) x) zeroHash 2210#64 t) :
    CheckedArrives p t (Chosen sp fs m G body i x) := by
  have env := r.env.within h.mem (by decide)
  have at_ (o : Nat) (fit : o + 8 ≤ 56) :=
    (r.header.field o 8 fit).keep h.mem (by decide)
  refine andThen (singleTest h.pc env rax ((h.live 15 (by decide)).trans r.holds)
    ((h.live 14 (by decide)).trans r.index) r.small (r.header.head 40 (by decide)).1
    (by rw [at_ 32 (by decide), at_ 24 (by decide)]; exact r.gap) r.count)
    fun u path hu => ?_
  obtain ⟨pc, tls, regs, mem⟩ := hu
  by_cases hit : isSingle x = true ∧ i < body.outputs.val.length
  · rw [ite_eq_left hit] at pc
    exact ⟨pc ▸ (by decide), u, .refl, .inr ⟨hit, h.move path pc tls (by decide) regs mem⟩⟩
  · rw [ite_eq_right hit] at pc
    refine ⟨pc ▸ (by decide), u, .refl, .inl ?_⟩
    have : hashOutputs body.outputs.val i x = zeroHash := by
      unfold hashOutputs
      cases one : isSingle x with
      | true =>
        have out : body.outputs.val.length ≤ i := by
          simpa [one] using hit
        simp [out]
      | false =>
        have : isNone x = true := by simpa [one] using some
        simp [this]
    rw [this]
    exact h.move path pc tls (by decide) regs mem

/-- From the cleared slots every hash type reaches the constructor or
the block for one output. -/
theorem Route.run (r : Route p sp m G cache tx x i body)
    (rax : t.regs 0 = resize false (typeWord x &&& 128#64))
    (h : Seat sp fs m G live zeroHash zeroHash zeroHash 1377#64 t) :
    CheckedArrives p t (Chosen sp fs m G body i x) := by
  have env := r.env.within h.mem (by decide)
  have cached := r.cached.after h.mem (by decide)
  have top {off : Word} {a b c : List UInt8} {u : State} (h : Seat sp fs m G live a b c off u) :=
    (h.live 4 (by decide)).trans r.top
  refine andThen (readyTest h.pc (top h) env ((h.live 2 (by decide)).trans r.rdx) rax cached.ready
    (cached.part 257 1 (by decide) (by decide)).1) fun t1 path hu => ?_
  obtain ⟨pc, tls, regs, rcx, mem⟩ := hu
  cases any : anyoneCanPay x with
  | true =>
    rw [any, ite_eq_left rfl] at pc
    have hp : hashPrevouts (inputCommitments body) x = zeroHash := by simp [hashPrevouts, any]
    have hs : hashSequence (inputCommitments body) x = zeroHash := by simp [hashSequence, any]
    have h1 : Seat sp fs m G live (hashPrevouts (inputCommitments body) x)
        (hashSequence (inputCommitments body) x) zeroHash 2632#64 t1 := by
      rw [hp, hs]
      exact h.move path pc tls (fun _ q => q) regs mem
    refine andThen (anyoneTest pc (r.env.within h1.mem (by decide))
      ((h1.live 12 (by decide)).trans r.part) rcx) fun t2 path2 hu => ?_
    obtain ⟨pc, tls, regs, mem⟩ := hu
    cases some : isSingle x || isNone x with
    | false =>
      rw [some, ite_eq_right (by decide)] at pc
      have h2 := h1.move path2 pc tls (fun _ q => q) regs mem
      exact r.last some h2
    | true =>
      rw [some, ite_eq_left rfl] at pc
      have h2 := h1.move path2 pc tls (fun _ q => q) regs mem
      have e2 := r.env.within h2.mem (by decide)
      refine andThen (baseReload pc e2 (top h2) (x := x) ?_) fun t3 path3 hu => ?_
      · rw [h2.mem.read (clearSpot sp 44#64 4 (by decide))]
        exact r.kind
      obtain ⟨pc, tls, regs, rax, mem⟩ := hu
      exact r.partly some rax (h2.move path3 pc tls (fun _ q => q) regs mem)
  | false =>
    rw [any, ite_eq_right (by decide)] at pc
    have h1 := h.move path pc tls (fun _ q => q) regs mem
    have e1 := r.env.within h1.mem (by decide)
    have c1 := r.cached.after h1.mem (by decide)
    have area := c1.part 161 32 (by decide) (by decide)
    refine andThen (prevoutsCopy pc (top h1) e1 ((h1.live 2 (by decide)).trans r.rdx) rcx
      (x := x) ?_ area.1 area.2) fun t2 path2 hu => ?_
    · rw [h1.mem.read (clearSpot sp 44#64 4 (by decide))]
      exact r.kind
    obtain ⟨pc, tls, regs, rax, mem⟩ := hu
    have s2 := h1.slots.first (fetch_changes _ sp 176#64 (cache + 161#64))
      (fetch_copy _ _ _)
    rw [c1.prevouts, ← mem] at s2
    have hp : hashPrevouts (inputCommitments body) x =
        Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst)) := by
      simp [hashPrevouts, any]
    rw [← hp] at s2
    have m2 : Changes (spots sp [hashes]) m t2.mem := by
      rw [mem]
      exact h1.mem.trans (hash_block (fetch_changes _ sp 176#64 _) (by decide))
    have l2 : ∀ j ∈ live, t2.regs j = G j := fun j q => (regs j q).trans (h1.live j q)
    have d2 := path2.direction.trans h1.direction
    have e2 := r.env.within m2 (by decide)
    cases some : isSingle x || isNone x with
    | true =>
      have hs : hashSequence (inputCommitments body) x = zeroHash := by
        simp only [hashSequence, Bool.or_assoc, some, Bool.or_true, ↓reduceIte]
      rw [some, ite_eq_left rfl] at pc
      have h2 : Seat sp fs m G live (hashPrevouts (inputCommitments body) x)
          (hashSequence (inputCommitments body) x) zeroHash 1451#64 t2 :=
        ⟨pc, l2, tls.trans h1.tls, d2, m2, hs.symm ▸ s2⟩
      refine andThen (partialJump pc e2 ((l2 12 (by decide)).trans r.part) some)
        fun t3 path3 hu => ?_
      obtain ⟨pc, tls, regs, mem⟩ := hu
      exact r.partly some (regs ▸ rax)
        (h2.move path3 pc tls (fun _ q => q) (fun j _ => congrFun regs j) mem)
    | false =>
      have hs : hashSequence (inputCommitments body) x =
          Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd)) := by
        simp only [hashSequence, Bool.or_assoc, any, some, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte]
      rw [some, ite_eq_right (by decide)] at pc
      have c2 := r.cached.after m2 (by decide)
      refine andThen (sequencesCopy pc ((l2 4 (by decide)).trans r.top) e2
        ((l2 2 (by decide)).trans r.rdx) ?_ (c2.part 193 32 (by decide) (by decide)).1)
        fun t3 path3 hu => ?_
      · rw [l2 12 (by decide), r.part]
        exact (part_test x).trans some
      obtain ⟨pc, tls', regs, mem⟩ := hu
      have s3 := s2.second (fetch_changes _ sp 208#64 (cache + 193#64))
        (fetch_copy _ _ _)
      rw [c2.sequences, ← mem, ← hs] at s3
      refine r.last some ⟨pc, fun j q => (regs j q).trans (l2 j q), (tls'.trans tls).trans h1.tls,
        path3.direction.trans d2, ?_, s3⟩
      rw [mem]
      exact m2.trans (hash_block (fetch_changes _ sp 208#64 _) (by decide))

/-- Every hash type reaches the main constructor with all three hashes.
For SINGLE this includes the calls that hash one output. -/
theorem Route.primed (r : Route p sp m G cache tx x i body)
    (rax : t.regs 0 = resize false (typeWord x &&& 128#64))
    (h : Seat sp fs m G live zeroHash zeroHash zeroHash 1377#64 t)
    (one : ∀ out, isSingle x = true → body.outputs.val[i]? = some out →
      ∃ row data, readLE m (tx + 24#64) 8 + word (40 * i) = row ∧ OutputRow p sp m row data out)
    (next : ∀ u, Primed sp fs m G body i x u → Served p (library p) post u) :
    Served p (library p) post t := by
  have sub : ∀ q ∈ [hashes], q ∈ selecting := by simp [selecting]
  refine Served.block (r.run rax h) fun u hu => ?_
  rcases hu with done | ⟨⟨isOne, lt⟩, h1⟩
  · exact next u ⟨done.pc, (done.live 4 (by decide)).trans r.top,
      fun j q => done.live j ((by decide : ∀ j ∈ [3, 13, 14, 15], j ∈ rest) j q), done.tls,
      done.direction, spots_mono done.mem sub, done.slots⟩
  obtain ⟨row, data, rows, rec⟩ := one _ isOne (List.getElem?_eq_getElem lt)
  have within : Within [hashes] := by decide
  have link := r.header.field 24 8 (by decide)
  refine single (g := u.regs) (r.env.within h1.mem within)
    ⟨h1.pc, (h1.live 4 (by decide)).trans r.top, fun _ _ => rfl, h1.tls, h1.direction,
      Changes.refl⟩
    ((h1.live 14 (by decide)).trans r.index) ((h1.live 15 (by decide)).trans r.holds)
    (by rw [link.keep h1.mem within]; exact rows) link (rec.after h1.mem within)
    fun v pt out => ?_
  have some : Clear (spots sp pairing) (sp + 176#64) 32 := clearSpot sp _ _ (by decide)
  have more : Clear (spots sp pairing) (sp + 208#64) 32 := clearSpot sp _ _ (by decide)
  refine next v ⟨pt.pc, pt.top, fun j q => ?_, pt.tls, pt.direction, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with rfl | rfl | rfl | rfl
    · exact (pt.kept 3 (by decide)).trans (h1.live 3 (by decide))
    · exact (pt.kept 13 (by decide)).trans (h1.live 13 (by decide))
    · exact (pt.kept 14 (by decide)).trans (h1.live 14 (by decide))
    · exact (pt.kept 15 (by decide)).trans (h1.live 15 (by decide))
  · exact (spots_mono h1.mem sub).trans (spots_cover pt.mem (by decide))
  · refine ⟨(pt.mem.argument some).trans h1.slots.prevouts,
      (pt.mem.argument more).trans h1.slots.sequences, ?_⟩
    rw [out, hashOutputs, isOne, ite_eq_left rfl, List.getElem?_eq_getElem lt]

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
