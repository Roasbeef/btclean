import BtcLean.Crypto.Shrincs.Params
/-!
  # SHRINCS addresses

  The reference's `Address` class and its twelve subclasses, as one
  inductive type with a constructor per subclass. Every constructor starts
  with the common prefix `height` (one byte) and `index` (eight bytes), then
  carries the subclass's payload fields in the reference's order.
  `Address.toBytes` is the reference's `to_bytes`, built from `pack`: the
  prefix, the address-type byte, and three 32-bit payload words, 22 bytes in
  all, big-endian.

  The reference's field annotations (`UInt8`, `UInt32`, `UInt64`) state
  ranges, not storage, so the fields here are `Nat`; `Address.InRange` states
  the ranges.

  Checked claims:
  - `Address.toBytes_length`: every address serializes to 22 bytes.
  - `Address.toBytes_injective`: on in-range addresses `toBytes` is
    injective.
  - `Address.wotsCGrind_toBytes_take_ten`: the first 10 bytes of an
    in-range `WotsCGrind` address's encoding, the part `H_grind` hashes,
    determine the address, so the truncation loses nothing.

  `AddressRange/` proves (`shrincsKeygenWith_eq_shrincsKeygen`,
  `shrincsSignWith_eq_shrincsSign`, `shrincsVerifyWith_eq_shrincsVerify`)
  that the result of each top-level function depends on its tweaked hashes
  and `H_grind` only at in-range addresses, with a counter below `2 ^ 64`
  when signing.

  Checked by inspection, not proved:
  - `H_grind`, which hashes only the first 10 bytes of its address, cannot
    collide in input layout with the other hashes.
  - Each `With` copy in `AddressRange/` replaces every addressed hash call of
    its original with an oracle call.
  - The message hashes and randomizer PRFs (`hMsgSl`, `hMsgSf`, `prfMsgSl`,
    `prfMsgSf`) take no address and are outside the address-range claim.
-/

namespace BtcLean.Shrincs

/-- A typed address for the tweakable hash functions. On the stateless path
`height` and `index` name a hypertree layer and an XMSS tree; on the stateful
path they name an FXMSS node. -/
inductive Address where
  /-- `WotsTwHash`: one step of a WOTS-TW chain. -/
  | wotsTwHash (height index keypairIndex chainIndex hashIndex : Nat)
  /-- `WotsTwPrf`: the secret start of a WOTS-TW chain. -/
  | wotsTwPrf (height index keypairIndex chainIndex : Nat)
  /-- `WotsTwPk`: the compression of a WOTS-TW public key. -/
  | wotsTwPk (height index keypairIndex : Nat)
  /-- `XmssTree`: a node of a hypertree XMSS tree. -/
  | xmssTree (height index treeHeight treeIndex : Nat)
  /-- `ForsTree`: a node or leaf of a FORS tree. -/
  | forsTree (height index keypairIndex treeHeight treeIndex : Nat)
  /-- `ForsRoots`: the compression of the FORS roots. -/
  | forsRoots (height index keypairIndex : Nat)
  /-- `ForsPrf`: the secret preimage of a FORS leaf. -/
  | forsPrf (height index keypairIndex treeIndex : Nat)
  /-- `WotsCHash`: one step of a WOTS+C chain. -/
  | wotsCHash (height index chainIndex hashIndex : Nat)
  /-- `WotsCPrf`: the secret start of a WOTS+C chain, bound to the tree shape
  and depth. -/
  | wotsCPrf (height index : Nat) (treeBalanced : Bool) (treeDepth chainIndex : Nat)
  /-- `WotsCPk`: the compression of a WOTS+C public key. -/
  | wotsCPk (height index : Nat)
  /-- `WotsCGrind`: the WOTS+C grinding hash. -/
  | wotsCGrind (height index : Nat)
  /-- `FxmssTree`: a node of the FXMSS tree. -/
  | fxmssTree (height index : Nat)
  deriving DecidableEq, Repr

namespace Address

/-- `Address.pack` of the reference: the one-byte height, eight-byte index,
one-byte address type, and three four-byte payload words, big-endian. -/
def pack (height index addressType : Nat) (word1 word2 word3 : Nat := 0) : List UInt8 :=
  toBytesBE 1 height ++ toBytesBE 8 index ++ toBytesBE 1 addressType
    ++ toBytesBE 4 word1 ++ toBytesBE 4 word2 ++ toBytesBE 4 word3

/-- `to_bytes` of each address subclass in the reference: `pack` with the
subclass's address type and its payload fields in their words. -/
def toBytes : Address → List UInt8
  | wotsTwHash h i keypair chain hash => pack h i slWotsTwHash keypair chain hash
  | wotsTwPrf h i keypair chain => pack h i slWotsTwPrf keypair chain
  | wotsTwPk h i keypair => pack h i slWotsTwPk keypair
  | xmssTree h i treeHeight treeIndex => pack h i slXmssTree 0 treeHeight treeIndex
  | forsTree h i keypair treeHeight treeIndex => pack h i slForsTree keypair treeHeight treeIndex
  | forsRoots h i keypair => pack h i slForsRoots keypair
  | forsPrf h i keypair treeIndex => pack h i slForsPrf keypair 0 treeIndex
  | wotsCHash h i chain hash => pack h i sfWotsCHash 0 chain hash
  | wotsCPrf h i balanced depth chain =>
    pack h i sfWotsCPrf ((if balanced then 1 else 0) * 2 ^ 24 + depth * 2 ^ 16) chain
  | wotsCPk h i => pack h i sfWotsCPk
  | wotsCGrind h i => pack h i sfWotsCGrind
  | fxmssTree h i => pack h i sfFxmssTree

/-- `pack` always produces 22 bytes. -/
theorem pack_length (height index addressType word1 word2 word3 : Nat) :
    (pack height index addressType word1 word2 word3).length = 22 := by
  simp [pack]

/-- Every address serializes to exactly 22 bytes. -/
theorem toBytes_length (adrs : Address) : adrs.toBytes.length = 22 := by
  cases adrs <;> simp [toBytes, pack]

/-- The six numbers `pack` lays out for an address: height, index, address
type and the three payload words. -/
def fields : Address → Nat × Nat × Nat × Nat × Nat × Nat
  | wotsTwHash h i keypair chain hash => (h, i, slWotsTwHash, keypair, chain, hash)
  | wotsTwPrf h i keypair chain => (h, i, slWotsTwPrf, keypair, chain, 0)
  | wotsTwPk h i keypair => (h, i, slWotsTwPk, keypair, 0, 0)
  | xmssTree h i treeHeight treeIndex => (h, i, slXmssTree, 0, treeHeight, treeIndex)
  | forsTree h i keypair treeHeight treeIndex => (h, i, slForsTree, keypair, treeHeight, treeIndex)
  | forsRoots h i keypair => (h, i, slForsRoots, keypair, 0, 0)
  | forsPrf h i keypair treeIndex => (h, i, slForsPrf, keypair, 0, treeIndex)
  | wotsCHash h i chain hash => (h, i, sfWotsCHash, 0, chain, hash)
  | wotsCPrf h i balanced depth chain =>
    (h, i, sfWotsCPrf, (if balanced then 1 else 0) * 2 ^ 24 + depth * 2 ^ 16, chain, 0)
  | wotsCPk h i => (h, i, sfWotsCPk, 0, 0, 0)
  | wotsCGrind h i => (h, i, sfWotsCGrind, 0, 0, 0)
  | fxmssTree h i => (h, i, sfFxmssTree, 0, 0, 0)

/-- An address serializes as `pack` of its six fields. -/
theorem toBytes_eq_pack (adrs : Address) : adrs.toBytes =
    pack adrs.fields.1 adrs.fields.2.1 adrs.fields.2.2.1 adrs.fields.2.2.2.1
      adrs.fields.2.2.2.2.1 adrs.fields.2.2.2.2.2 := by
  cases adrs <;> rfl

/-- Every field of an address lies in the range its annotation in the
reference states: height and tree depth below `2 ^ 8`, index below `2 ^ 64`,
and every other field below `2 ^ 32`. -/
def InRange : Address → Prop
  | wotsTwHash h i keypair chain hash =>
    h < 2 ^ 8 ∧ i < 2 ^ 64 ∧ keypair < 2 ^ 32 ∧ chain < 2 ^ 32 ∧ hash < 2 ^ 32
  | wotsTwPrf h i keypair chain => h < 2 ^ 8 ∧ i < 2 ^ 64 ∧ keypair < 2 ^ 32 ∧ chain < 2 ^ 32
  | wotsTwPk h i keypair => h < 2 ^ 8 ∧ i < 2 ^ 64 ∧ keypair < 2 ^ 32
  | xmssTree h i treeHeight treeIndex =>
    h < 2 ^ 8 ∧ i < 2 ^ 64 ∧ treeHeight < 2 ^ 32 ∧ treeIndex < 2 ^ 32
  | forsTree h i keypair treeHeight treeIndex =>
    h < 2 ^ 8 ∧ i < 2 ^ 64 ∧ keypair < 2 ^ 32 ∧ treeHeight < 2 ^ 32 ∧ treeIndex < 2 ^ 32
  | forsRoots h i keypair => h < 2 ^ 8 ∧ i < 2 ^ 64 ∧ keypair < 2 ^ 32
  | forsPrf h i keypair treeIndex => h < 2 ^ 8 ∧ i < 2 ^ 64 ∧ keypair < 2 ^ 32 ∧ treeIndex < 2 ^ 32
  | wotsCHash h i chain hash => h < 2 ^ 8 ∧ i < 2 ^ 64 ∧ chain < 2 ^ 32 ∧ hash < 2 ^ 32
  | wotsCPrf h i _ depth chain => h < 2 ^ 8 ∧ i < 2 ^ 64 ∧ depth < 2 ^ 8 ∧ chain < 2 ^ 32
  | wotsCPk h i => h < 2 ^ 8 ∧ i < 2 ^ 64
  | wotsCGrind h i => h < 2 ^ 8 ∧ i < 2 ^ 64
  | fxmssTree h i => h < 2 ^ 8 ∧ i < 2 ^ 64

/-- `pack` is injective on fields within their byte widths: equal outputs
come from equal heights, indexes, types and payload words. -/
theorem pack_injective {h₁ i₁ t₁ a₁ b₁ c₁ h₂ i₂ t₂ a₂ b₂ c₂ : Nat}
    (hh₁ : h₁ < 256 ^ 1) (hi₁ : i₁ < 256 ^ 8) (ht₁ : t₁ < 256 ^ 1) (ha₁ : a₁ < 256 ^ 4)
    (hb₁ : b₁ < 256 ^ 4) (hc₁ : c₁ < 256 ^ 4)
    (hh₂ : h₂ < 256 ^ 1) (hi₂ : i₂ < 256 ^ 8) (ht₂ : t₂ < 256 ^ 1) (ha₂ : a₂ < 256 ^ 4)
    (hb₂ : b₂ < 256 ^ 4) (hc₂ : c₂ < 256 ^ 4)
    (h : pack h₁ i₁ t₁ a₁ b₁ c₁ = pack h₂ i₂ t₂ a₂ b₂ c₂) :
    h₁ = h₂ ∧ i₁ = i₂ ∧ t₁ = t₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  simp only [pack, List.append_assoc] at h
  obtain ⟨e₁, h⟩ := List.append_inj h (by simp)
  obtain ⟨e₂, h⟩ := List.append_inj h (by simp)
  obtain ⟨e₃, h⟩ := List.append_inj h (by simp)
  obtain ⟨e₄, h⟩ := List.append_inj h (by simp)
  obtain ⟨e₅, e₆⟩ := List.append_inj h (by simp)
  exact ⟨toBytesBE_injective hh₁ hh₂ e₁, toBytesBE_injective hi₁ hi₂ e₂,
    toBytesBE_injective ht₁ ht₂ e₃, toBytesBE_injective ha₁ ha₂ e₄,
    toBytesBE_injective hb₁ hb₂ e₅, toBytesBE_injective hc₁ hc₂ e₆⟩

/-- The six fields of an in-range address fit their byte widths. -/
theorem fields_inRange {adrs : Address} (h : adrs.InRange) :
    adrs.fields.1 < 256 ^ 1 ∧ adrs.fields.2.1 < 256 ^ 8 ∧ adrs.fields.2.2.1 < 256 ^ 1 ∧
      adrs.fields.2.2.2.1 < 256 ^ 4 ∧ adrs.fields.2.2.2.2.1 < 256 ^ 4 ∧
      adrs.fields.2.2.2.2.2 < 256 ^ 4 := by
  cases adrs <;> simp only [InRange, fields] at h ⊢ <;> (try split) <;>
    simp only [slWotsTwHash, slWotsTwPrf, slWotsTwPk, slXmssTree, slForsTree, slForsRoots,
        slForsPrf, sfWotsCHash, sfWotsCPk, sfWotsCGrind, sfFxmssTree, sfWotsCPrf] <;> omega

/-- In-range addresses with the same six fields are equal; in particular
addresses of different kinds have different address-type fields. -/
theorem fields_injective {a b : Address} (ha : a.InRange) (hb : b.InRange)
    (h : a.fields = b.fields) : a = b := by
  cases a <;> cases b <;> simp only [fields, InRange, Prod.mk.injEq, slWotsTwHash, slWotsTwPrf,
    slWotsTwPk, slXmssTree, slForsTree, slForsRoots, slForsPrf, sfWotsCHash, sfWotsCPk,
    sfWotsCGrind, sfFxmssTree, sfWotsCPrf, wotsTwHash.injEq, wotsTwPrf.injEq, wotsTwPk.injEq,
    xmssTree.injEq, forsTree.injEq, forsRoots.injEq, forsPrf.injEq, wotsCHash.injEq,
    wotsCPrf.injEq, wotsCPk.injEq, wotsCGrind.injEq, fxmssTree.injEq, reduceCtorEq,
    false_and, and_false]
    at ha hb h ⊢ <;>
    first
    | omega
    | (rename_i _ _ b₁ _ _ _ _ b₂ _ _; cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega)

/-- `Address.toBytes` is injective on in-range addresses: distinct addresses,
of the same kind or of different kinds, serialize to distinct bytes. -/
theorem toBytes_injective {a b : Address} (ha : a.InRange) (hb : b.InRange)
    (h : a.toBytes = b.toBytes) : a = b := by
  rw [toBytes_eq_pack, toBytes_eq_pack] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := fields_inRange ha
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := fields_inRange hb
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := pack_injective h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ k₅ k₆ h
  exact fields_injective ha hb (by simp [Prod.ext_iff, e₁, e₂, e₃, e₄, e₅, e₆])

/-- The first 10 bytes of `pack` are the height, the index and the address
type. -/
theorem pack_take_ten (height index addressType word1 word2 word3 : Nat) :
    (pack height index addressType word1 word2 word3).take 10 =
      toBytesBE 1 height ++ toBytesBE 8 index ++ toBytesBE 1 addressType := by
  have h : pack height index addressType word1 word2 word3 =
      (toBytesBE 1 height ++ toBytesBE 8 index ++ toBytesBE 1 addressType) ++
        (toBytesBE 4 word1 ++ toBytesBE 4 word2 ++ toBytesBE 4 word3) := by
    simp only [pack, List.append_assoc]
  rw [h, List.take_left' (by simp)]

/-- The first 10 bytes of an in-range `WotsCGrind` address's encoding, the
bytes `H_grind` hashes, determine it: an in-range address of any kind whose
encoding starts with the same 10 bytes is that address. -/
theorem wotsCGrind_toBytes_take_ten {height index : Nat} {b : Address}
    (ha : (wotsCGrind height index).InRange) (hb : b.InRange)
    (h : b.toBytes.take 10 = (wotsCGrind height index).toBytes.take 10) :
    b = wotsCGrind height index := by
  rw [toBytes_eq_pack, toBytes_eq_pack, pack_take_ten, pack_take_ten, List.append_assoc,
    List.append_assoc] at h
  obtain ⟨k₁, k₂, k₃, -, -, -⟩ := fields_inRange hb
  obtain ⟨h₁, h₂, h₃, -, -, -⟩ := fields_inRange ha
  obtain ⟨e₁, h⟩ := List.append_inj h (by simp)
  obtain ⟨e₂, e₃⟩ := List.append_inj h (by simp)
  have f₁ := toBytesBE_injective k₁ h₁ e₁
  have f₂ := toBytesBE_injective k₂ h₂ e₂
  have f₃ := toBytesBE_injective k₃ h₃ e₃
  cases b <;> simp only [fields, slWotsTwHash, slWotsTwPrf, slWotsTwPk, slXmssTree, slForsTree,
    slForsRoots, slForsPrf, sfWotsCHash, sfWotsCPk, sfWotsCGrind, sfFxmssTree, sfWotsCPrf]
    at f₁ f₂ f₃ ⊢ <;> first | omega | simp [f₁, f₂]

end Address

end BtcLean.Shrincs
