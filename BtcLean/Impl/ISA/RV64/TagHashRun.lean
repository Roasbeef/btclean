import BtcLean.Impl.ISA.RV64.TagHashAbsorb
import BtcLean.Impl.ISA.RV64.TagRuns

/-!
  # TaggedHash from entry to return on RV64

  This module joins the blocks of chainhash.TaggedHash with the calls between
  them, for a list of one message.

  Checked claims:
  * Every run returns the address of a new object that holds the tagged hash of
    the message, whether or not the tag is in the table of precomputed digests.
  * Apart from the runtime only the argument slots of the caller change.
-/

namespace BtcLean.Impl.ISA.RV64.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (quad words)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a list link : Word}
  {depth e fee cost : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {digest input msg : List UInt8}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- The function closes the state and returns the digest in a new object. -/
theorem deliver (needs : Needs p lib H e fee I start) (deep : e ≤ depth) (some' : 80 ≤ depth)
    (b : On [(280, 8, list), (144, 8, 0), (336, 8, 1), (0, 8, link)] cost s.mem)
    (run : Runs (here + 562) sp g s) (stream : ShaStream.At s.mem (sp + word 152) msg)
    (short : msg.length < 2 ^ 61) (even : link &&& ~~~1 = link)
    (room : cost + (fee + H.charge 32) ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 296) g t ∧
      On [(288, 8, t.regs 10), (0, 8, link)] (cost + (fee + H.charge 32)) t.mem ∧
      New p H (t.regs 10) 32 first t.mem ∧
      ShaReply.argument t.mem (t.regs 10) 32 = Sha256.sha256 msg) s := by
  have code := needs.code (btcdRV64TaggedHashBase, btcdRV64TaggedHash) (by simp [codes])
  refine .block (close b code (needs.code _ (by simp [codes])) run)
    fun u ⟨b1, same, at_, u10, u11, u12, u13⟩ => ?_
  have f := b1.kept.frame
  have paid := b1.effect.grown.room
  rw [← same] at stream
  refine (needs.sha.sum I start msg u
    (at_.enter f (needs.code _ (by simp [codes])) deep (by decide) (by decide))
    (by rw [at_.run.stack, u10]; exact lend b1 deep stream) short ⟨u11, u12, u13⟩
    (by omega)).run
    fun t ⟨back, t11, _, read, free, live, out, effect⟩ => ?_
  -- The slice of the digest belongs to no stack, and later steps do not change it.
  have slice : Source p H ⟨sp, depth, layout.top⟩ t.mem (t.regs 10) 32 :=
    ⟨read, ⟨read.1, fun i hi => GoHeap.fresh_safe f.used.whole (free i hi) (live i hi)⟩,
      ⟨read.1, fun i hi => f.used.free_off f.held (free i hi)⟩⟩
  have b2 := b1.called at_ effect (of_decide_eq_true rfl) (by decide)
  refine .block (alloc b2.rebase code (needs.code _ (by simp [codes])) (at_.back back))
    fun u ⟨b3, at_, u10⟩ => ?_
  have left := b2.effect.grown.room
  have left' := b3.effect.grown.room
  refine b3.make (needs.makes.array .hash) at_ (needs.code _ (by simp [codes])) deep (by decide)
    needs.hash u10 (by change H.charge 32 ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun v run b4 new => ?_
  refine .block (fill b4.rebase code run) fun u ⟨b5, at_, u10, u11, u12⟩ => ?_
  have fresh := new.before b3.effect.grown
  have grown := b5.effect.grown
  have own := (new.owned b3.kept.frame).after grown
  have b5 := b4.join b5
  have f := b5.kept.frame
  have low : 40 ≤ layout.top := by decide
  refine (HashSet.set_run (dst := v.regs 10) (src := t.regs 10)
    (at_.enter f (d := 80) (needs.code _ (by simp [codes])) some' low (by decide))
    (needs.code _ (by simp [codes])) (needs.code _ (by simp [codes]))
    (needs.code _ (by simp [codes])) needs.moves le_rfl u10 u11 (u12.trans t11)
    (by rw [at_.run.stack]; exact own.enter f some' low)
    (by rw [at_.run.stack]; exact (b5.source slice).enter f some' low)).bind
    fun w ⟨back, w10, same, effect⟩ => ?_
  rw [at_.run.stack] at effect
  have b6 := b5.fills own fresh.free effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (leave b6 code even (at_.back back) w10)
    fun q ⟨run, q10, qm⟩ => .done ⟨run, ?_, ?_, ?_⟩
  · rw [q10, qm]
    refine (b2.join b6).weaken ?_
    change cost + fee + (0 + H.charge 32 + 0 + 0) ≤ _
    omega
  · rw [q10, qm]
    exact (fresh.before b2.effect.grown).after (grown.trans effect.grown)
  rw [q10, qm, same]
  exact (argument_same b5 slice (by decide)).trans out

/-- Every run of TaggedHash from its entry returns the tagged hash in a new
object. -/
theorem hash_run {tag : String} (needs : Needs p lib H e fee I start)
    (enter : GoEnter p H depth 56 here btcdRV64TaggedHash I start s) (deep : 296 + e ≤ depth)
    (some' : 376 ≤ depth)
    (args : Args p H ⟨s.regs 2, depth, 56⟩ I start tag.toUTF8.toList input s)
    (short : input.length + 64 < 2 ^ 61) (room : fee + H.charge 32 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ New p H (t.regs 10) 32 s.mem t.mem ∧
      ShaReply.argument t.mem (t.regs 10) 32 = Secp256k1.taggedHash tag input ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 48)] (fee + H.charge 32) s.mem
        t.mem) s := by
  obtain ⟨size, narrow, enough, key, bytes, one, ⟨even, legal⟩, row, count, fits, source,
    text⟩ := args
  have code := needs.code (btcdRV64TaggedHashBase, btcdRV64TaggedHash) (by simp [codes])
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 296)
    (rs := []) enter (show 296 + (depth - 296) ≤ depth by omega) (by decide)
  have calls : e ≤ depth - 296 := by omega
  have lower {src : Word} {n : Nat} (h : Source p H ⟨s.regs 2, depth, 56⟩ s.mem src n) :
      Source p H ⟨sp, depth - 296, layout.top⟩ s.mem src n := by
    subst down
    exact h.callee (k := 296) (d := depth - 296) enter.frame.held (by dsimp only; omega)
      (show 352 ≤ 296 + 56 by decide)
  have same {q : Memory} (f : GoFrame p H ⟨sp, depth - 296, layout.top⟩ (s.regs 27) I start q) :
      ShaReply.argument q (s.regs 10) (word tag.toUTF8.toList.length) = tag.toUTF8.toList := by
    refine (f.argument ?_).trans bytes
    rw [show (word tag.toUTF8.toList.length).toNat = _ from Nat.mod_eq_of_lt (by omega)]
    exact key.mono fun _ h => h.2
  have tagAt {q : Memory} (f : GoFrame p H ⟨sp, depth - 296, layout.top⟩ (s.regs 27) I start q)
      {slots : Nat} (low : slots ≤ 352) :
      Source p H ⟨sp, e, slots⟩ q (s.regs 10) tag.toUTF8.toList.length :=
    (Source.input f (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)).enter f calls low
  -- The digest of the tag is in the frame.
  have rest {t : State} {m : Memory} {a : Word} (run : Runs (here + 434) sp (s.regs 27) t)
      (b : Stage p H layout [] sp (s.regs 27) (depth - 296) I start s.mem (quad 64 (words m a) ++
        saved (s.regs 10) (s.regs 11) (s.regs 12) (s.regs 13) (s.regs 1)) 0 t.mem)
      (copy : ShaReply.argument m a 32 = Sha256.sha256 tag.toUTF8.toList) :
      Served p lib (fun t => Back s t ∧ New p H (t.regs 10) 32 s.mem t.mem ∧
        ShaReply.argument t.mem (t.regs 10) 32 = Secp256k1.taggedHash tag input ∧
        GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 48)] (fee + H.charge 32) s.mem
          t.mem) t := by
    refine (absorb needs calls b run copy even legal ⟨lower row, count, fits, lower source, text⟩
      short).bind fun t ⟨run, b, stream⟩ => ?_
    refine Served.mono (deliver needs calls (by omega) b run stream (by
        simp only [List.length_append, Sha256.sha256_length]
        omega) enter.even (by omega)) fun t ⟨run, b, new, out⟩ => ?_
    have ⟨back, effect⟩ := close b run
    exact ⟨back, new, out, by simpa using effect⟩
  refine .block (ask b code (needs.code _ (by simp [codes])) run rfl rfl rfl rfl rfl one needs.cell)
    fun u ⟨b1, at_, u10, u11, u12, u13⟩ => ?_
  have f := b1.kept.frame
  refine (needs.looks I start tag.toUTF8.toList u
    (at_.enter f (needs.code _ (by simp [codes])) calls (show 40 ≤ 352 by decide) (by decide)) u10
    (needs.type.now f) (by rw [u11]; exact needs.tags) needs.zero (u13.trans size) narrow
    (by rw [u12, at_.run.stack]; exact tagAt f (by decide))
    (by rw [u12]; exact same f)).run fun t ⟨back, value, found, effect⟩ => ?_
  have b2 := b1.called at_ effect (of_decide_eq_true rfl) (by decide)
  have fixed : ShaReply.argument t.mem (t.regs 10) 32 = ShaReply.argument start (t.regs 10) 32 :=
    b2.kept.frame.argument (value.mono fun _ h => h.2)
  refine .block (copy b2 code (needs.code _ (by simp [codes])) (at_.back back) rfl value)
    fun u ⟨b3, ends⟩ => ?_
  rcases ends with ⟨some, run⟩ | ⟨_, at_, u10, u11, u12⟩
  · exact rest run b3 (fixed.trans (found some))
  have f := b3.kept.frame
  refine (needs.sha.single I start tag.toUTF8.toList u
    (at_.enter f (needs.code _ (by simp [codes])) calls (show 64 ≤ 352 by decide) (by decide))
    (by omega) (u11.trans size) (by rw [u12]; exact enough.1) (by rw [u12]; exact enough.2)
    (by rw [u10, at_.run.stack]; exact tagAt f (by decide))
    (by rw [u10, u11, size]; exact same f)).run fun t ⟨back, out, effect⟩ => ?_
  have b4 := (b3.forget fun q mem => List.mem_append_right _ mem).called at_ effect
    (of_decide_eq_true rfl) (by decide)
  rw [at_.run.stack] at out
  exact .block (copied b4 code (at_.back back)) fun u ⟨run, b5⟩ => rest run b5 out

end BtcLean.Impl.ISA.RV64.TagHash
