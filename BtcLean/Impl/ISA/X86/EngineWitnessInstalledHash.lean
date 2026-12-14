import BtcLean.Impl.ISA.X86.EngineWitnessInstalledSha
import BtcLean.Impl.ISA.X86.EngineWitnessHashOrigin

/-!
  # The x86-64 hash publication over an installed transaction image

  Checked claims:
  * The actual request preserves the engine and script headers outside
    the mutable fields through the three primitive replies.
  * Any installed caller reaches publication with the computed
    HASH160 of the original key, with independent scratch choices.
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

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The initial pop, hash services, wrapper returns and result stores
leave both original headers and all fixed engine fields intact. -/
theorem FromConstructor.publish {ret post : State}
    (fields : FromConstructor m i sig h v.mem)
    (request : RequestAt m i sig h signature key v out)
    (held : DigestKept out.mem ret.mem) (placed : PlacedHash ret post) :
    FromConstructor m i sig h post.mem := by
  apply fields.after
  intro a n read
  have depth := read.dup.2.2.2.2.2.1
  have protectedRead : RV64.Span (prior 4) a n :=
    read.held (priorSpan (by decide)) (priorSpan (by decide))
  have scratch : DisjointRead 0x7000 hashScratch a n :=
    read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  have frame : DisjointRead hashFrame 448 a n :=
    read.apart frameApart (separate (by decide) (by decide) (by decide))
  have slot : DisjointRead (StackPush.slot (window 2) 2) 24 a n :=
    read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  rw [placed.memory]
  exact (publishedRead protectedRead depth slot _).trans
    ((held _ _ protectedRead scratch).trans (request.2.1.keep frame depth))

/-- On the memory carrying both scripts and the linked code, every
scratch choice in the three primitive replies reaches the same
constructor configuration and the actual result publication. -/
theorem installedHash
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    HashThroughIn m i sig h signature key fun post =>
      HashOrigin m i sig h post.mem ∧ FromConstructor m i sig h post.mem := by
  obtain ⟨arg, alloc, _, u, request, fields, _, _, start, upper⟩ :=
    installedSha valid fit unlock size ok
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) unlock.parses (unlock.pairLength.trans (by decide))
  refine ⟨u, start, start.request, ?_⟩
  intro first
  have reply := start.accept first
  have returned := start.finish src ⟨first, reply⟩
  obtain ⟨t, call⟩ := returned.arrive src (ripemdCodeIn ok)
    (ok.readField (i := 6) rfl) (DigestLayout.parserIn ok)
  obtain ⟨w, write⟩ := call.toWrite src
  refine ⟨_, t, w, reply, write, ?_⟩
  intro second
  obtain ⟨v, yes, after⟩ := write.finish src second
  obtain ⟨s, enter⟩ := after.toSum write.2.1 src
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, sum, done⟩ := enter.finish src third
  obtain ⟨mid, resumed⟩ := done.leave enter.1 src
  obtain ⟨ret, hashed⟩ := resumed.leave src
  have kept := (upper.trans write.preserve).trans (hashed.upper after enter done resumed)
  have links := request.links.afterHash kept
  obtain ⟨post, placed⟩ := hashed.place (DigestLayout.setupIn ok)
    (DigestLayout.codeIn ok 31 rfl (by decide +kernel)) links
  refine ⟨out, mid, ret, post, sum, done, resumed, hashed, placed, ?_, request.origin kept placed,
    fields.publish request kept placed⟩
  rw [placed.memory]
  exact hashed.held.data.publish src links hashed.digest

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
