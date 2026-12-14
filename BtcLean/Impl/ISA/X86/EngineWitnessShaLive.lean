import BtcLean.Impl.ISA.X86.EngineWitnessShaCall

/-!
  # Live x86-64 data across the hash call frame

  Checked claims:
  * The bounded hash frame is separate from both scriptSig payloads,
    the engine, retained stack headers, allocated result and code.
  * The SHA-256 caller keeps the real inputs and both code images.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.Scan (Framed)

variable {heap next : Memory} {t u : State}

/-- Machine reads needed by the hash caller and the following opcode. -/
structure HashLive (m heap : Memory) (sig : List UInt8) (signature key : Script.Token) : Prop where
  /-- Protected reads agree with the original selected spend. -/
  kept : Core.Heap.Preserved live old 296 m heap
  /-- The calling routine's image is still executable. -/
  caller : Loaded live old heap btcdAMD64Hash160Base btcdAMD64Hash160
    (UserSpan permissions.executable btcdAMD64Hash160Base btcdAMD64Hash160.size)
  /-- The complete SHA-256 entry image is executable. -/
  sha : Loaded live old heap btcdAMD64Sha256Base btcdAMD64Sha256
    (UserSpan permissions.executable btcdAMD64Sha256Base btcdAMD64Sha256.size)
  /-- The engine charged both OP_DUP and OP_HASH160. -/
  charge : readLE heap (window 0 + 376) 8 = 2
  /-- The current script is the locking script. -/
  index : readLE heap (window 0 + 160) 8 = 1
  /-- The pop left two occupied slots. -/
  head : SliceAt heap (window 0 + 288) (window 2) 2 1003
  /-- The first scriptSig item remains in the lower slot. -/
  first : PushItem permissions heap (window 2) 0xc000 sig.length 0 sig.length 0 signature
  /-- The upper item holds the original public key. -/
  second : PushItem permissions heap (window 2) 0xc000 sig.length
    signature.byteSize sig.length 1 key
  /-- The result object remains zero pending the digest copy. -/
  clear : ∀ j : Nat, j < 20 → heap (window 4 + word j) = 0

/-- The request and checked hash invocation provide every retained read. -/
theorem HashAt.views (run : HashAt m i sig h signature key t) :
    HashLive m t.mem sig signature key := by
  obtain ⟨_, kept, caller, sha, charge, index, head, first, second, clear, _⟩ := run
  exact ⟨kept, caller, sha, charge, index, head, first, second, clear⟩

/-- Any instructions confined to the protected stack keep the earlier script
and both live stack slots, even when the return areas overlap. -/
theorem HashLive.afterStack {low : Word} {size : Nat}
    (data : HashLive m heap sig signature key)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (base : 0x7000 ≤ low.toNat) (limit : low.toNat + size ≤ old.toNat + 296)
    (writes : Framed heap next low size) :
    HashLive m next sig signature key := by
  have left := limit.trans (by decide : old.toNat + 296 ≤ 2 ^ 64)
  have preserved : Core.Heap.Preserved live old 296 m next := fun x n held gap =>
    (writes _ _ (outside base limit held gap)).trans (data.kept x n held gap)
  have raw : (word sig.length).toNat = sig.length := by
    have bound := lt_of_le_of_lt src.fits src.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have item {j pos : Nat} {token : Script.Token} (bound : j < 2)
      (before : PushItem permissions heap (window 2) 0xc000 sig.length pos sig.length j token) :
      PushItem permissions next (window 2) 0xc000 sig.length pos sig.length j token := by
    have array : DisjointRead low size (window 2) 48 :=
      separate left (by decide) (.inl (limit.trans (by decide)))
    have extend := fun h => PushItem.keep (token := token) (pos := pos) (d := j) h src
      data.kept preserved (fun off n fits => writes _ _ (array.field off n (by omega)))
    rw [raw] at extend
    exact extend before
  have digest : DisjointRead low size (window 4) 20 :=
    separate left (by decide) (.inl (limit.trans (by decide)))
  have apart : DisjointRead low size (window 0) 440 :=
    separate left (by decide) (.inl (limit.trans (by decide)))
  have engine (off : Nat) (fit : off + 8 ≤ 440) := writes _ _ (apart.field off 8 fit)
  have kept : Core.Heap.Preserved live old 296 heap next := fun _ _ held gap =>
    writes _ _ (outside base limit held gap)
  exact ⟨preserved, data.caller.after kept, data.sha.after kept,
    (engine 376 (by decide)).trans data.charge, (engine 160 (by decide)).trans data.index,
    ⟨(engine 288 (by decide)).trans data.head.1,
      (engine 296 (by decide)).trans data.head.2.1,
      (engine 304 (by decide)).trans data.head.2.2⟩,
    item (j := 0) (by decide) data.first, item (j := 1) (by decide) data.second,
    fun j hj => (writes.byte digest hj).trans (data.clear j hj)⟩

/-- Any instructions confined to the hash frame keep the earlier script
and both live stack slots, even when the return areas overlap. -/
theorem HashLive.after (data : HashLive m heap sig signature key)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (writes : Framed heap next hashFrame 448) :
    HashLive m next sig signature key :=
  data.afterStack src (by decide) (by decide) writes

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
