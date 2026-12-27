import BtcLean.Block.BlockHash
import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Wide.Repeat

/-!
  # The hash of a block header in Core on x86-64

  `CBlockHeader::GetHash` hashes the six fields of a header one after the other
  and hashes the digest again.

  Checked claims:
  * `leads_blockHash`: the function stores the block hash of the header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Serialize (Codec encodeBitVecLE_length)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HeaderAt Spells buffered_across spells_across spells_number)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {x : BlockHeader}

private theorem size_word (n : UInt32) : (Codec.encode n).length = 4 := encodeBitVecLE_length 4 _

/-- The message is short. -/
local macro "fits" : tactic => `(tactic|
  (simp only [List.length_append, List.length_nil, size_word, Hash256.length_val]; decide))

/-- The places of a call of the hasher. -/
local macro "site" : tactic => `(tactic| (constructor <;> x_side))

/-- A change apart from the hasher. -/
local macro "away" : tactic => `(tactic| (simp only [↓readPut]; region))

/-- What the stores before a call changed. -/
local macro "moved" : tactic => `(tactic| ((try simp only [↓readPut]) <;> region))

/-- A field that was copied to the stack. -/
local macro "word" : tactic => `(tactic|
  (x_fact; rw [BitVec.ushiftRight_zero, narrow_wide]))

/-- The frame between two calls. -/
private structure Frame (p : Permissions) (fs : Word) (x : BlockHeader) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreHeaderAMD64.image heap
  hasher : Linked p hasherImage heap
  header : HeaderAt (user p) (r 6) x heap
  u3 : u 3 = r 4 - 136#64
  u4 : u 4 = r 4 - 152#64
  u5 : u 5 = r 6
  u12 : u 12 = r 7
  kept : Keeps [13, 14, 15] u r
  forward : Forward u
  s12 : readLE heap (r 4 - 8#64) 8 = r 12
  s5 : readLE heap (r 4 - 16#64) 8 = r 5
  s3 : readLE heap (r 4 - 24#64) 8 = r 3
  sg : readLE heap (r 4 - 32#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 7, 32), (r 4 - 4264#64, 4264)] m heap

/-- The function has stored the hash. -/
private abbrev Hashed (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (x : BlockHeader) :
    State → Prop :=
  Returned saved ⟨coreAMD64BlockHashBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 4264#64, 4264)]
    fun q heap => q 0 = r 7 ∧ Spells (r 7) x.hash.bytes heap

section
variable (host : Host p lib fs) (cover : lib.Covers (CoreSha.library p))
  (link : Canonical (readLE m (r 4) 8))
  (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264)) (top : Shown (reads p) 8 (r 4, 8))
  (dst : Owned (reads p) (writes p) 1 (r 7, 32)) (gap : Apart (r 4 - 4264#64, 4264) (r 7, 32))
  (back : Apart (r 4, 8) (r 7, 32))

include host cover link stack top dst gap back

set_option maxRecDepth 65536 in
/-- The second round hashes the digest `d` of the first. -/
private theorem second {u : Nat → Word} {g : Flags} {heap : Memory} {d : List UInt8}
    (frame : Frame p fs x r m u heap) (digest : Spells (r 7) d heap) (length : d.length = 32) :
    Leads p lib ⟨coreAMD64BlockHashBase + 217#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64BlockHashBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 4264#64, 4264)]
        fun q heap => q 0 = r 7 ∧ Spells (r 7) (Sha256.sha256 ([] ++ d)) heap) := by
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  obtain
    ⟨code, hasher, header, u3, u4, u5, u12, kept, forward, s12, s5, s3, sg, changes⟩ := frame
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherReset cover hasher (site := by site) with q heap changes ⟨prior, same⟩
  have digest := spells_across digest (heap := heap) (rs := [(r 4 - 4264#64, 4264)]) (by region)
    length (by region)
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherWrite cover hasher (site := by site) (al := 1)
    (prior := buffered_across prior (rs := [(r 4 - 160#64, 8)]) (by moved) (by away))
    (text := spells_across digest (rs := [(r 4 - 160#64, 8)]) (by moved) length (by away))
    (length := length) (small := by decide) with q heap changes ⟨prior, same⟩
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherFinalize cover hasher (site := by site) (al := 1)
    (prior := buffered_across prior (rs := [(r 4 - 160#64, 8)]) (by moved) (by away))
    with q heap changes digest
  have code' := code .blockHash
  x_run code'
  x_run code'
  x_return
  exact ⟨by x_fact, digest⟩

set_option maxRecDepth 65536 in
/-- The end of the first round. -/
private theorem first {u : Nat → Word} {g : Flags} {heap : Memory}
    (frame : Frame p fs x r m u heap)
    (prior : Buffered heap (r 4 + 18446744073709551480#64) ([] ++ Codec.encode x.version ++
      x.prevBlockHash.bytes ++ x.merkleRoot.bytes ++ Codec.encode x.time ++ Codec.encode x.bits ++
      Codec.encode x.nonce)) :
    Leads p lib ⟨coreAMD64BlockHashBase + 191#64, u, g, heap, fs⟩ (Hashed r f m fs x) := by
  have final := fun u g heap d => second (u := u) (g := g) (heap := heap) (f := f) (x := x) (d := d)
    host cover link stack top dst gap back
  have message : x.hash.bytes = Sha256.sha256 ([] ++ Sha256.sha256 ([] ++ Codec.encode x.version ++
      x.prevBlockHash.bytes ++ x.merkleRoot.bytes ++ Codec.encode x.time ++ Codec.encode x.bits ++
      Codec.encode x.nonce)) := by
    simp only [List.nil_append, List.append_assoc]
    rfl
  rw [Hashed, message]
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  obtain
    ⟨code, hasher, header, u3, u4, u5, u12, kept, forward, s12, s5, s3, sg, changes⟩ := frame
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherFinalize cover hasher (site := by site) (al := 1)
    (prior := buffered_across prior (rs := [(r 7, 32), (r 4 - 160#64, 8)]) (by moved) (by away))
    with q heap changes digest
  refine final _ _ _ _ ?_ digest (Sha256.sha256_length _)
  constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- The three numbers behind the hashes. -/
private theorem numbers (origin : HeaderAt (user p) (r 6) x m) {u : Nat → Word}
    {g : Flags} {heap : Memory} (frame : Frame p fs x r m u heap)
    (prior : Buffered heap (r 4 + 18446744073709551480#64) ([] ++ Codec.encode x.version ++
      x.prevBlockHash.bytes ++ x.merkleRoot.bytes)) :
    Leads p lib ⟨coreAMD64BlockHashBase + 116#64, u, g, heap, fs⟩ (Hashed r f m fs x) := by
  have final := fun u g heap => first (u := u) (g := g) (heap := heap) (f := f) (x := x)
    host cover link stack top dst gap back
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  obtain
    ⟨code, hasher, header, u3, u4, u5, u12, kept, forward, s12, s5, s3, sg, changes⟩ := frame
  have ⟨object, _, _, _, time, bits, nonce⟩ := origin
  obtain ⟨shown, fixed⟩ := object.user
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 4 - 148#64, 4), (r 4 - 160#64, 8)]) (by moved)
      (by away)) (text := spells_number (x := x.time) (by word)) (length := size_word _)
    (small := by fits) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 4 - 144#64, 4), (r 4 - 160#64, 8)]) (by moved)
      (by away)) (text := spells_number (x := x.bits) (by word)) (length := size_word _)
    (small := by fits) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 4 - 140#64, 4), (r 4 - 160#64, 8)]) (by moved)
      (by away)) (text := spells_number (x := x.nonce) (by word)) (length := size_word _)
    (small := by fits) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  refine final _ _ _ ?_ prior
  constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- `CBlockHeader::GetHash` stores the hash of the header RSI at RDI. -/
theorem leads_blockHash (df : Forward r) (code : Linked p CoreHeaderAMD64.image m)
    (hasher : Linked p hasherImage m) (header : HeaderAt (user p) (r 6) x m) :
    Leads p lib ⟨coreAMD64BlockHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64BlockHashBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 4264#64, 4264)]
        fun q heap => q 0 = r 7 ∧ Spells (r 7) x.hash.bytes heap) := by
  have final := fun u g heap => numbers (u := u) (g := g) (heap := heap) (f := f) (x := x)
    host cover link stack top dst gap back header
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  have ⟨object, version, _, _, _, _, _⟩ := header
  obtain ⟨shown, fixed⟩ := object.user
  have code' := code .blockHash
  x_run code'
  x_clear heap changes zeros
  have code' := code .blockHash
  x_run code'
  x_call leads_hasher cover hasher (site := by site) with q heap changes prior
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 4 - 152#64, 4), (r 4 - 160#64, 8)]) (by moved)
      (by away)) (text := spells_number (x := x.version) (by word)) (length := size_word _)
    (small := by fits) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 4 - 160#64, 8)]) (by moved) (by away))
    (text := by simp only [↓readPut]; exact header.previous)
    (length := x.prevBlockHash.length_val) (small := by fits) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  x_run code'
  x_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 4 - 160#64, 8)]) (by moved) (by away))
    (text := by simp only [↓readPut]; exact header.root) (length := x.merkleRoot.length_val)
    (small := by fits) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  refine final _ _ _ ?_ prior
  constructor <;> x_fact

end

end BtcLean.Impl.ISA.X86.Chain
