import BtcLean.Impl.ISA.X86.GoClassifies
import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.HashSet
import BtcLean.Impl.ISA.X86.TagHashAbsorb

/-!
  # TaggedHash from entry to return on x86-64

  This module joins the blocks of chainhash.TaggedHash with the calls between
  them, for a list of one message.

  Checked claims:
  * Every run returns the address of a new object that holds the tagged hash of
    the message, whether or not the tag is in the table of precomputed digests.
  * Apart from the runtime only the argument slots of the caller change.
-/

namespace BtcLean.Impl.ISA.X86.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a tag len cap list link : Word}
  {depth e fee cost : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {digest input msg : List UInt8}

/-- The state in which the function has returned the hash `out`. -/
def Ended (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (cost : Nat) (out : List UInt8) (t : State) : Prop :=
  Runs link (sp + word 304) g t ∧ Kept p H layout sp g depth I start first [] cost t.mem ∧
    New p H (t.regs 0) 32 first t.mem ∧ ShaReply.argument t.mem (t.regs 0) 32 = out

/-- The routine after a function that writes to a new object of the routine and
to the first bytes of its frame. -/
private theorem _root_.BtcLean.Impl.ISA.X86.Kept.fills {L : Layout} {base ret o : Word}
    {more n k : Nat} {heap : Memory} {l : Segwit.Fields} {u : State}
    (h : Kept p H L sp g depth I start first l cost m) (at_ : Enters base ret sp g m u)
    (deep : 8 ≤ depth) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m)
    (free : ∀ i, i < n → ¬H.live first (o + word i))
    (e : GoEffect p writerAssert H (u.regs 4) [(o, n), (u.regs 4 + 8, k)] more u.mem heap)
    (avoid : Segwit.Avoid l [(0, k)] L.top) (fits : k ≤ L.frame) :
    Kept p H L sp g depth I start first l (cost + more) heap := by
  rw [at_.up] at e
  exact h.filled own free (at_.effect h.frame deep e fun r mem => .inr ⟨r, mem, .refl r⟩) avoid fits

/-- The function closes the state and returns the digest in a new object. -/
theorem deliver (needs : Needs p lib H e fee I start) (deep : 8 + e ≤ depth) (some' : 96 ≤ depth)
    (h : Kept p H layout sp g depth I start first
      [(272, 8, list), (136, 8, 0), (336, 8, 1), (296, 8, link)] cost s.mem)
    (run : Runs (here + 390) sp g s) (stream : ShaStream.At s.mem (sp + word 144) msg)
    (short : msg.length < 2 ^ 61) (canonical : link.toNat < 2 ^ 47)
    (room : cost + (fee + H.charge 32) ≤ H.room first) :
    Served p lib (Ended p H sp g link depth I start first (cost + (fee + H.charge 32))
      (Sha256.sha256 msg)) s := by
  have user := needs.user
  have code := needs.code (btcdAMD64TaggedHashBase, btcdAMD64TaggedHash) (by simp [codes])
  have push : 8 ≤ depth := by omega
  refine .block (close h.rebase code user push run) fun u ⟨at_, u0, u3, u1, u7⟩ => ?_
  have before := h.effect.grown.trans (at_.hidden h.frame push).grown
  refine (needs.sha.sum I start msg u
    (at_.enter h.frame (needs.code _ (by simp [codes])) deep (by decide) (by decide))
    (by rw [u0]; exact lend h at_ deep stream) short ⟨u3, u1, u7⟩
    (by have := before.room; omega)).run
    fun t ⟨back, t3, _, read, free, live, out, effect⟩ => ?_
  have frame := at_.callee h.frame (d := e) (slots := 40) deep (by decide)
  -- The slice of the digest belongs to no stack, and later steps do not change it.
  have slice : Source p H ⟨sp, depth, layout.top⟩ t.mem (t.regs 0) 32 :=
    ⟨read, ⟨read.1, fun i hi => GoHeap.fresh_safe (at_.frame h.frame push).used.whole
        (free i hi) (live i hi)⟩,
      ⟨read.1, fun i hi => (at_.frame h.frame push).used.free_off h.frame.held (free i hi)⟩⟩
  have k := (h.forget (l' := [(296, 8, link)]) (List.forall_mem_cons.mpr
    ⟨by field_mem, List.forall_mem_nil _⟩)).called at_ push effect (of_decide_eq_true rfl)
    (by decide)
  refine .block (alloc k.rebase code user push (at_.back back)) fun u ⟨m1, k1, at_, u0⟩ => ?_
  have left : 0 + H.charge GoType.hash.size ≤ H.room t.mem := by
    have := k.effect.grown.room
    change 0 + H.charge 32 ≤ _
    omega
  refine k1.make needs.makes at_ (needs.code _ (by simp [codes])) deep (by decide) needs.hash
    u0 left (of_decide_eq_true rfl) (by decide) fun v run k2 own new => ?_
  refine .block (fill k2.rebase code user push run) fun u ⟨m3, k3, at_, u0, u3, u1⟩ => ?_
  have grown := k3.effect.grown
  have own := own.after grown
  have k3 := k2.join k3
  have hidden := at_.hidden k3.frame push
  have away : 40 ≤ 8 + layout.top := by decide
  refine (HashSet.set_run (dst := v.regs 0) (src := t.regs 0)
    (at_.enter k3.frame (d := 88) (needs.code _ (by simp [codes])) some' away (by decide))
    (needs.code _ (by simp [codes])) (needs.code _ (by simp [codes])) user needs.copies le_rfl u0 u3
    (by rw [u1, t3]) (at_.owned k3.frame some' away own)
    (k3.passes at_ some' away (k3.source slice))).bind fun w ⟨back, w0, same, effect⟩ => ?_
  have k4 := k3.fills at_ push own new.free effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (leave k4 code user canonical (at_.back back) w0)
    fun q ⟨run, q0, qm⟩ => .done ⟨run, ?_, ?_, ?_⟩
  · rw [qm]
    refine ((k.join k4).forget (l' := []) (List.forall_mem_nil _)).weaken ?_
    change cost + fee + (0 + H.charge 32 + 0 + 0) ≤ _
    omega
  · rw [q0, qm]
    exact (new.toNew.before k.effect.grown).after ((grown.trans hidden.grown).trans effect.grown)
  rw [q0, qm, same]
  exact (argument_same (k3.entered at_ push) slice (by decide)).trans out

/-- Every run of TaggedHash from its entry returns the tagged hash in a new
object. -/
theorem hash_run {tag : String} (needs : Needs p lib H e fee I start)
    (enter : GoEnter p H depth 56 here btcdAMD64TaggedHash I start s)
    (deep : 304 + e ≤ depth) (some' : 392 ≤ depth)
    (args : Args p H ⟨s.regs 4, depth, 56⟩ I start tag.toUTF8.toList input s)
    (short : input.length + 64 < 2 ^ 61) (room : fee + H.charge 32 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ New p H (t.regs 0) 32 s.mem t.mem ∧
      ShaReply.argument t.mem (t.regs 0) 32 = Secp256k1.taggedHash tag input ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 48)] (fee + H.charge 32) s.mem
        t.mem) s := by
  obtain ⟨size, narrow, enough, key, bytes, one, ⟨row, count, fits, source, text⟩, legal⟩ := args
  have user := needs.user
  have code := needs.code (btcdAMD64TaggedHashBase, btcdAMD64TaggedHash) (by simp [codes])
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 296)
    (rs := []) enter (show 296 + (depth - 296) ≤ depth by omega) (by decide)
  have push : 8 ≤ depth - 296 := by omega
  have calls : 8 + e ≤ depth - 296 := by omega
  have k := b.kept
  have lower {src : Word} {n : Nat} (h : Source p H ⟨s.regs 4, depth, 56⟩ s.mem src n) :
      Source p H ⟨sp, depth - 296, layout.top⟩ s.mem src n := by
    subst down
    exact h.callee (k := 296) (d := depth - 296) enter.frame.held (by dsimp only; omega)
      (show 352 ≤ 296 + 56 by decide)
  have same {q : Memory} (f : GoFrame p H ⟨sp, depth - 296, layout.top⟩ (s.regs 14) I start q) :
      ShaReply.argument q (s.regs 0) (word tag.toUTF8.toList.length) = tag.toUTF8.toList := by
    refine (f.argument ?_).trans bytes
    rw [show (word tag.toUTF8.toList.length).toNat = _ from Nat.mod_eq_of_lt (by omega)]
    exact key.mono fun _ h => h.2
  -- The digest of the tag is in the frame.
  have rest {t : State} {m : Memory} {a : Word} (run : Runs (here + 229) sp (s.regs 14) t)
      (k : Kept p H layout sp (s.regs 14) (depth - 296) I start s.mem (hashed m a ++
        saved (s.regs 0) (s.regs 3) (s.regs 1) (s.regs 7) (readLE s.mem (s.regs 4) 8)) 0 t.mem)
      (copy : ShaReply.argument m a 32 = Sha256.sha256 tag.toUTF8.toList) :
      Served p lib (fun t => Back s t ∧ New p H (t.regs 0) 32 s.mem t.mem ∧
        ShaReply.argument t.mem (t.regs 0) 32 = Secp256k1.taggedHash tag input ∧
        GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 48)] (fee + H.charge 32) s.mem
          t.mem) t := by
    refine (absorb needs calls k run copy ⟨⟨lower row, count, fits, lower source, text⟩, legal⟩
      short).bind
      fun t ⟨run, k, stream⟩ => ?_
    refine Served.mono (deliver needs calls (by omega) k run stream (by
        simp only [List.length_append, Sha256.sha256_length]
        omega) enter.canonical (by omega)) fun t ⟨run, k, new, out⟩ => ?_
    have ⟨back, effect⟩ := close (b.turn k) run
    exact ⟨back, new, out, by simpa using effect⟩
  refine .block (ask k code user push run rfl rfl rfl rfl one needs.cell)
    fun u ⟨m1, k1, at_, u0, u3, u1, u7⟩ => ?_
  have frame := at_.frame k1.frame push
  have tagAt : Source p H ⟨sp, depth - 296, layout.top⟩ m1 (s.regs 0) tag.toUTF8.toList.length :=
    .input k1.frame (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)
  refine (needs.looks I start tag.toUTF8.toList u
    (at_.enter k1.frame (needs.code _ (by simp [codes])) calls (by decide) (by decide)) u0
    (needs.type.now frame) (by rw [u3]; exact needs.tags) needs.zero (u7.trans size) narrow
    (by rw [u1]; exact k1.passes at_ calls (by decide) tagAt)
    (by rw [u1]; exact same frame)).run fun t ⟨back, value, found, effect⟩ => ?_
  have k2 := k1.called at_ push effect (of_decide_eq_true rfl) (by decide)
  refine .block (copy k2.rebase code user push (at_.back back) rfl value)
    fun u ⟨m3, k3, ends⟩ => ?_
  have k3 := k2.join k3
  rcases ends with ⟨some, run, rfl⟩ | ⟨_, at_, u0, u3, u1⟩
  · exact rest run k3 (found some)
  have frame := at_.frame k3.frame push
  have tagAt : Source p H ⟨sp, depth - 296, layout.top⟩ m3 (s.regs 0) tag.toUTF8.toList.length :=
    .input k3.frame (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)
  refine (needs.sha.single I start tag.toUTF8.toList u
    (at_.enter k3.frame (needs.code _ (by simp [codes])) calls (by decide) (by decide)) (by omega)
    (u3.trans size) (by rw [u1]; exact enough)
    (by rw [u0]; exact k3.passes at_ calls (by decide) tagAt)
    (by rw [u0, u3, size]; exact same frame)).run fun t ⟨back, out, effect⟩ => ?_
  have k4 := (k3.forget fun q mem => List.mem_append_right _ mem).called at_ push effect
    (of_decide_eq_true rfl) (by decide)
  rw [at_.up] at out
  exact .block (copied k4.rebase code user (at_.back back)) fun u ⟨run, k5⟩ =>
    rest run (k4.join k5) out

end BtcLean.Impl.ISA.X86.TagHash
