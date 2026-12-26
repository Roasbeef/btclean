import BtcLean.Impl.ISA.X86.ExecuteDupStep
import BtcLean.Impl.ISA.X86.ExecuteReadyPush
import BtcLean.Impl.ISA.X86.ExecuteReceiver

/-!
  # OP_DUP in every state of the loop on x86-64

  Checked claims:
  * From the call of Step at OP_DUP the loop reaches the state after this
    opcode, for every script and every stack with a free slot.
  * The slice header of the top item is copied to the next slot, and the lower
    slots keep their values.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept field_apart)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {H : GoHeap} {I : Word → Prop}
  {k : Site} {c : Cursor} {old fs vm pair main bp ra g data index capacity ordinal ptr len room :
  Word} {bytes : List UInt8} {pos d count : Nat} {t : State}

/-- OP_DUP leads to the next test of the outcome. -/
theorem PushReady.dupped (env : LoopEnv p live m old g vm pair main)
    (ready : PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat
      (d + 1) ordinal (word count) t)
    (header : SliceAt t.mem (main + word (24 * d)) ptr len room)
    (ctx : ParseInput p live m old g data capacity bytes)
    (helper : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (guard : (readLE m (g + 16) 8).toNat < (dupBase (child old) + 128).toNat)
    (bound : bytes.length ≤ 10000) (charge : count < 201) (depth : d + 1 ≤ 1000)
    (op : bytes[pos]'ready.remaining.1 = 118) :
    Spend.Parses (bytes.drop (pos + 1)) ∧ CheckedArrives p t (fun w =>
      Stepped live m old fs vm main bp ra g data index bytes (pos + 1) capacity.toNat
        (d + 2) ordinal (word (count + 1)) w ∧
      EngineKept vm t.mem w.mem ∧ SliceAt w.mem (main + word (24 * (d + 1))) ptr len room ∧
      ∀ off n : Nat, off + n ≤ 24 * (d + 1) →
        readLE w.mem (main + word off) n = readLE t.mem (main + word off) n) := by
  have engine := env.held.engine
  have space := env.space ctx (d := d + 1) (by omega)
  obtain ⟨parsed, u, path⟩ := ready.readDup env.images env.parser ctx
    (env.access ctx) bound op
  have gap := separate env.clear
  have keep : Preserved live old 296 m u.mem := fun a n alive away =>
    (path.kept (separate (env.free a n alive away))
      ((engine.apart alive).storeField 176 88 (by decide))).trans (ready.kept a n alive away)
  have away (off n : Nat) (fits : off + n ≤ 24 * (d + 1)) :
      readLE u.mem (main + word off) n = readLE t.mem (main + word off) n :=
    path.kept (env.outside.flip.field off n (by omega))
      ((space.away.flip.storeField 176 88 (by decide)).field off n (by omega))
  have source : SliceAt u.mem (StackPush.slot main d) ptr len room := by
    have at_ (j : Nat) : main + word (24 * d) + BitVec.ofNat 64 j = main + word (24 * d + j) := by
      rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]
    have field (j : Nat) (small : j ≤ 16) :
        readLE u.mem (main + word (24 * d) + BitVec.ofNat 64 j) 8 =
          readLE t.mem (main + word (24 * d) + BitVec.ofNat 64 j) 8 := by
      rw [at_]
      exact away _ 8 (by omega)
    exact ⟨(field 0 (by decide)).trans header.1, (field 8 (by decide)).trans header.2.1,
      (field 16 (by decide)).trans header.2.2⟩
  obtain ⟨⟨_, _, _, alt, tap, cond, minimal⟩, _, head, cnt⟩ :=
    path.dupContext gap ready.context ready.header
  have call := path.dupCall
  rw [ready.entry.2.2.2.2.1, ready.entry.2.2.2.2.2.1] at call
  have run := call.dup charge depth engine env.setup (frameAccess env.parser ctx) env.code helper
    env.frame space env.free env.clear keep guard tap ⟨cnt, cond, alt, minimal⟩ head source
  refine ⟨parsed, arrives_bind ⟨by rw [ready.entry.1]; decide, u, path.trace, rfl⟩ fun _ eq => ?_⟩
  subst eq
  refine arrives_mono run.arrives fun w ⟨done, charged⟩ => ?_
  have post := done.after charged ready path env.held env.setup env.parser ctx space env.frame
    env.free gap keep
  obtain ⟨pc, sp, bp', thread, seg, lo, hi, r0, r3, mem, top, old', new⟩ := id done
  have quiet : DisjointRead (StackPush.slot main (d + 1)) 24 (child old) 440 := by
    simpa [StackPush.slot] using env.outside.storeField (24 * (d + 1)) 24 (by omega)
  refine ⟨⟨⟨pc, sp, thread, seg, lo, hi, r0⟩, post.saved, ?_, post.kept, post.context, top,
    post.next, post.err, post.position, post.current, post.charged⟩, ?_, new, post.previous⟩
  · refine (done.read (receiver_low _) ?_ ((gap.flip.storeField 376 8 (by decide)).field 360 8
      (by decide)) ((gap.flip.storeField 296 8 (by decide)).field 360 8 (by decide))
      (quiet.field 360 8 (by decide))).trans (path.receiver gap)
    intro i hi
    simp only [dupBase]
    bv_omega
  · intro off n fits token_ depth_ count_
    have frame := gap.field off n fits
    refine (done.read (fun i hi => le_trans (by decide) (frame i hi))
      (env.frame.engine.field off n fits)
      (field_apart fits (by omega) (by decide)) (field_apart fits (by omega) (by decide))
      ((space.away.storeField (24 * (d + 1)) 24 (by omega)).field off n fits)).trans
      (path.kept frame (field_apart (at_ := 176) (size := 88) fits (by omega) (by decide)))

/-- OP_DUP in the loop. -/
theorem Ready.dup (h : Ready p H I k c t) (items : c.items = d + 1)
    (header : SliceAt t.mem (k.main + word (24 * d)) ptr len room)
    (helper : Linked p I t.mem (btcdAMD64DupNBase, btcdAMD64DupN))
    (bound : c.bytes.length ≤ 10000) (charge : c.count < 201) (depth : d + 1 ≤ 1000)
    (op : c.bytes[c.pos]'h.step.remaining.1 = 118) :
    CheckedArrives p t fun u =>
      Passed p H I k { c with pos := c.pos + 1, items := d + 2, count := c.count + 1 } u ∧
      Since p H I k 0 (d + 1) t.mem u.mem ∧
      SliceAt u.mem (k.main + word (24 * (d + 1))) ptr len room := by
  have step := h.step
  rw [items] at step
  have f := h.world.frame
  have guard : (readLE t.mem (k.g + 16) 8).toNat < (dupBase (child k.old) + 128).toNat := by
    have := f.bound
    have := h.world.deep
    have at_ : dupBase (child k.old) + 128 = base k.old - 200 := by
      simp only [dupBase, base]
      bv_omega
    rw [at_]
    bv_omega
  have code : Loaded (Wide H I k.old) k.old t.mem btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size) :=
    ⟨helper.2.2, helper.1, helper.2.1.mono fun _ mem => .inl (.inl mem), fun i hi =>
      of_byte (area_quiet f.held h.world.deep (f.off _ (helper.2.1.2 i hi))).1.1⟩
  refine arrives_mono (step.dupped (h.world.wide h.script) header (script_wide h.script) code guard
    bound charge depth op).2 fun u ⟨after, engine, copy, slots⟩ => ?_
  obtain ⟨frame, grown, world⟩ := h.world.stepped after.kept h.script
  exact ⟨⟨world, script_after h.script (kept_wide after.kept), after.rebase⟩,
    ⟨frame, grown, engine, slots, h.world.cached after.kept⟩, copy⟩

end BtcLean.Impl.ISA.X86.Execute
