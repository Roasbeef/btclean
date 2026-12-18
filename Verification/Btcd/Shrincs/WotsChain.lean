import Shrincs.HasherRep
import Shrincs.Address

/-!
  # WOTS chain iteration

  `(*hasher).wotsTWChain(x, start, stop, …)` and
  `(*hasher).wotsCChain(x, start, stop, …)` build the chain's hash address
  with hash word 0 and hand it to `fChain`, which rewrites only that last
  word for each step `j` with `start ≤ j < stop`. `wpFChainRep` proves the
  loop; this module supplies the address fact it needs, that the spec's
  address for step `j` is the first 18 bytes of the step-0 address followed
  by `j` in four big-endian bytes, and concludes that the two methods compute
  the spec's `wotsTwChainIter` and `wotsCChainIter`.

  Checked claims:
  - `pack_lastWord`: an address with last word `j` is the first 18 bytes of
    the same address with any other last word, followed by `j`.
  - `wpWotsTWChain`: `wotsTWChain` returns `wotsTwChainIter`.
  - `wpWotsCChain`: `wotsCChain` returns `wotsCChainIter`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- An address packed with last word `j` is the first 18 bytes of the same
address packed with any last word `w3`, followed by `j` in four big-endian
bytes. -/
theorem pack_lastWord (h i ty w1 w2 w3 j : Nat) :
    BtcLean.Shrincs.Address.pack h i ty w1 w2 j =
      (BtcLean.Shrincs.Address.pack h i ty w1 w2 w3).take 18 ++
        BtcLean.Shrincs.toBytesBE 4 j := by
  simp only [BtcLean.Shrincs.Address.pack]
  rw [List.take_left' (by simp)]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`wotsTWChain` is the spec's WOTS-TW chain.** On a hasher keyed to
`pkSeed`, `t.wotsTWChain(x, start, stop, layer, tree, keypair, chain)` for a
16-byte node `x` returns `wotsTwChainIter x start stop pkSeed layer tree
keypair chain`, and gives the hasher back. -/
theorem wpWotsTWChain (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (x : List UInt8) (start stop : w32) (layer : w8) (tree : w64) (keypair chain : w32)
    (hx : x.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed : IProp GF) }}
      (App (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsTWChain"))
        (Val #(array.mk 16 (ofU8 x) : GoArray w8 16))) (Val #start)) (Val #stop))
        (Val #layer)) (Val #tree)) (Val #keypair)) (Val #chain))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.wotsTwChainIter x start.toNat stop.toNat
          pkSeed layer.toNat tree.toNat keypair.toNat chain.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpWotsTWHashAddr K layer tree keypair chain (W32 0)
  wp_apply wpFChainRep marshaled H t pkSeed adrs_ptr
      (BtcLean.Shrincs.Address.wotsTwHash layer.toNat tree.toNat keypair.toNat chain.toNat (W32 0).toNat).toBytes (DFrac.own 1)
      (fun j => BtcLean.Shrincs.Address.wotsTwHash layer.toNat tree.toNat keypair.toNat chain.toNat j)
      (fun j _ => by
        simp only [BtcLean.Shrincs.Address.toBytes]; exact pack_lastWord ..)
      x start stop (BtcLean.Shrincs.Address.toBytes_length _) hx $$ [Hr adrs] as ⟨Hr, Ha⟩
  · iframe
  rw [show BtcLean.Shrincs.chainSteps
      (fun j n => BtcLean.Shrincs.hashF pkSeed (BtcLean.Shrincs.Address.wotsTwHash layer.toNat tree.toNat keypair.toNat chain.toNat j) n) x start.toNat
      (stop.toNat - start.toNat) = BtcLean.Shrincs.wotsTwChainIter x start.toNat stop.toNat pkSeed layer.toNat tree.toNat
        keypair.toNat chain.toNat from rfl]
  iapply HΦ $$ Hr

/-- **`wotsCChain` is the spec's WOTS+C chain.** On a hasher keyed to
`pkSeed`, `t.wotsCChain(x, start, stop, height, index, chain)` for a
16-byte node `x` returns `wotsCChainIter x start stop pkSeed height index
chain`, and gives the hasher back. -/
theorem wpWotsCChain (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (x : List UInt8) (start stop : w32) (height : w8) (index : w64) (chain : w32)
    (hx : x.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCChain"))
        (Val #(array.mk 16 (ofU8 x) : GoArray w8 16))) (Val #start)) (Val #stop))
        (Val #height)) (Val #index)) (Val #chain))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.wotsCChainIter x start.toNat stop.toNat
          pkSeed height.toNat index.toNat chain.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpWotsCHashAddr K height index chain (W32 0)
  wp_apply wpFChainRep marshaled H t pkSeed adrs_ptr
      (BtcLean.Shrincs.Address.wotsCHash height.toNat index.toNat chain.toNat (W32 0).toNat).toBytes (DFrac.own 1)
      (fun j => BtcLean.Shrincs.Address.wotsCHash height.toNat index.toNat chain.toNat j)
      (fun j _ => by
        simp only [BtcLean.Shrincs.Address.toBytes]; exact pack_lastWord ..)
      x start stop (BtcLean.Shrincs.Address.toBytes_length _) hx $$ [Hr adrs] as ⟨Hr, Ha⟩
  · iframe
  rw [show BtcLean.Shrincs.chainSteps
      (fun j n => BtcLean.Shrincs.hashF pkSeed (BtcLean.Shrincs.Address.wotsCHash height.toNat index.toNat chain.toNat j) n) x start.toNat
      (stop.toNat - start.toNat) = BtcLean.Shrincs.wotsCChainIter x start.toNat stop.toNat pkSeed height.toNat index.toNat
        chain.toNat from rfl]
  iapply HΦ $$ Hr

end
end ShrincsGo
end Perennial
