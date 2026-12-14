import BtcLean.Crypto.Shrincs.Layout.Sign
import BtcLean.Crypto.Shrincs.Layout.Mode
import BtcLean.Crypto.Shrincs.Layout.SignError
import BtcLean.Crypto.Shrincs.Scheme
/-!
  # A SHRINCS key of any layout and mode

  btcd's `PrivateKey` with its layout and mode: `generate` is btcd's
  `generateKey` (`GenerateKey`, `GenerateStatefulKey` and, with the
  single-leaf layout `unbalanced 0`, `GenerateStatelessKey`) and `sign` is
  `PrivateKey.Sign`. A key holds its roots, so signing does not rebuild them.

  The stateful signature is the reference's,
  `leaf_height ‖ R ‖ leaf_index ‖ WOTS+C signature ‖ authentication path`,
  with `R` and the digest from the reference's `PRF_msg_sf` and `H_msg_sf`.
  Only the WOTS+C chain secrets and the authentication path depend on the
  layout (`Layout/Sign`). The stateless signature is the reference's
  `0xff ‖ SLH-DSA signature`, unchanged. `sign` has no counterpart of
  btcd's `WithAuxRand` option: its stateless signatures are the
  deterministic ones, with `pk_seed` as the randomizer's seed, and hedged
  stateless signatures are not modelled.

  Verification is not modelled here: there is nothing to model. A verifier
  sees one leaf and its path, so the verifier of every layout is the
  reference's `shrincsVerify`, and `Layout/Correct` proves that it accepts
  every signature `sign` returns.
-/

namespace BtcLean.Shrincs

/-- A key: the secret and public parts of btcd's `PrivateKey`, its layout and
its mode. -/
structure LayoutKey where
  /-- The FXMSS layout. -/
  layout : Layout
  /-- Which paths the key signs on. -/
  mode : Mode
  /-- `sk_seed`, after the mode's derivation. -/
  skSeed : List UInt8
  /-- `sk_prf`. -/
  skPrf : List UInt8
  /-- `pk_seed`. -/
  pkSeed : List UInt8
  /-- The seed of the WOTS+C chain secrets (`layoutLeafSeed`). -/
  leafSeed : List UInt8
  /-- `sl_root`, or the disabled root. -/
  slRoot : List UInt8
  /-- `sf_root`, or the disabled root. -/
  sfRoot : List UInt8
  deriving Repr

namespace LayoutKey

/-- The WOTS+C public key at `(index, depth)` of a tree of layout `t` whose
chain secrets come from `leafSeed`. -/
def leafPk (leafSeed pkSeed : List UInt8) (t : Layout) (index depth : Nat) : List UInt8 :=
  layoutWotsCPk (wotsCSecret leafSeed pkSeed t.shape t.depth (fxmssHeight - depth) index) pkSeed
    (fxmssHeight - depth) index

/-- Every WOTS+C public key is 16 bytes. -/
theorem leafPk_length (leafSeed pkSeed : List UInt8) (t : Layout) (index depth : Nat) :
    (leafPk leafSeed pkSeed t index depth).length = 16 := by
  simp [leafPk, layoutWotsCPk]

/-- btcd's `generateKey`: the key a 48-byte seed gives with a valid layout and
a mode, or `none` for a seed of another length or an invalid layout. A path
the mode disables gets the disabled root, and its tree is not built. -/
def generate (seed : List UInt8) (t : Layout) (mode : Mode) : Option LayoutKey :=
  if seed.length ≠ 48 ∨ t.valid = false then none
  else
    let skSeed := mode.skSeed (slice seed 0 16)
    let pkSeed := slice seed 32 48
    let leafSeed := layoutLeafSeed skSeed t
    some {
      layout := t
      mode := mode
      skSeed := skSeed
      skPrf := slice seed 16 32
      pkSeed := pkSeed
      leafSeed := leafSeed
      slRoot := if mode.stateless then
          xmssNode skSeed 0 sphxXmssHeight pkSeed (sphxLayerCount - 1) 0
        else Mode.disabledRoot
      sfRoot := if mode.stateful then layoutRoot (leafPk leafSeed pkSeed t) pkSeed t 0 0
        else Mode.disabledRoot }

/-- The 48-byte public key `pk_seed ‖ sl_root ‖ sf_root`. -/
def pubkey (k : LayoutKey) : List UInt8 := k.pkSeed ++ k.slRoot ++ k.sfRoot

/-- btcd's `signStateful`: the signature of the leaf at `(index, depth)`. -/
def signStateful (k : LayoutKey) (message ctx : List UInt8) (index depth : Nat) :
    Except LayoutSignError (List UInt8) :=
  let height := fxmssHeight - depth
  let bound := contextPrefix ctx ++ k.slRoot ++ message
  let r := prfMsgSf k.skPrf k.pkSeed height index bound
  let digest := hMsgSf r k.pkSeed k.sfRoot height index bound
  match layoutWotsCSign digest
      (wotsCSecret k.leafSeed k.pkSeed k.layout.shape k.layout.depth height index) k.pkSeed
      height index with
  | .error _ => .error .grindExhausted
  | .ok w =>
    .ok (toBytesBE 1 height ++ r ++ toBytesBE (leafIndexSize depth) index ++
      (w ++ layoutAuthPath (leafPk k.leafSeed k.pkSeed k.layout) k.pkSeed k.layout index depth))

/-- btcd's `signStateless`: `0xff` and the reference's SLH-DSA signature of
`sf_root ‖ message`, with `pk_seed` as the randomizer's seed. -/
def signStateless (k : LayoutKey) (message ctx : List UInt8) : List UInt8 :=
  toBytesBE 1 fxmssHeight ++ slhDsaSign (k.sfRoot ++ message) ctx k.skSeed k.skPrf k.pkSeed
    k.slRoot none

/-- btcd's `PrivateKey.Sign` without `WithAuxRand`: with a counter that
selects a leaf, a stateful signature; otherwise a stateless one, which is
deterministic. A path the mode disables refuses. -/
def sign (k : LayoutKey) (message ctx : List UInt8) (ctr : Option Nat) :
    Except LayoutSignError (List UInt8) :=
  if 255 < ctx.length then .error .contextTooLong
  else
    let stateful : Option (Nat × Nat) := match ctr with
      | some c => k.layout.leaf c
      | none => none
    if ctr.isSome && !k.mode.stateful then .error .statefulDisabled
    else match stateful with
      | some (index, depth) => k.signStateful message ctx index depth
      | none =>
        if k.mode.stateless then .ok (k.signStateless message ctx)
        else .error .statelessDisabled

end LayoutKey

end BtcLean.Shrincs
