import BtcLean.Impl.ISA.RV64.MultisigLoaded
import BtcLean.Impl.ISA.RV64.MultisigReplies
import BtcLean.Impl.ISA.RV64.MultisigVerify

/-!
  # An empty signature in the walk of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * With an empty signature the opcode only checks the encoding of the key and
    goes back to the head of the walk.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Turn)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src rec : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost i j : Nat} {flags : Script.Flags} {ctx : SpendContext} {script code : List UInt8}
  {start : Memory} {recs : List Word} {key sig : Item} {s : State}

/-- A key of the call is an item of the stack. -/
theorem Env.key_at (env : Env p S V I c cur index flags script start)
    (turn : Turn c recs i j rec key sig) : key.At p I start :=
  env.items key (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_left _ turn.key_mem))))

/-- A signature of the call is an item of the stack. -/
theorem Env.sig_at (env : Env p S V I c cur index flags script start)
    (turn : Turn c recs i j rec key sig) : sig.At p I start :=
  env.items sig (List.mem_cons_of_mem _ (List.mem_append_left _ turn.sig_mem))

/-- The pass over an empty signature. -/
theorem Loaded.empty
    (at_ : Loaded p H I sp depth c flags start keys sigs recs src cap code cost i j rec key sig s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (turn : Turn c recs i j rec key sig)
    (none : sig.bytes = []) :
    Served p lib (Moved p H I sp depth c flags ctx start keys sigs recs src cap script code
      cost i j) s := by
  obtain ⟨pc, thread, walk, ⟨kptr, klen, -⟩, -, -, -, h⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc thread walk kptr klen h
  rw [ite_eq_left none] at pc
  subst pc
  refine .block (emptySignature (r := r) (env.seat h.paused.frame frame) walk.stack)
    fun u ⟨pc1, link1, sp1, g1, a0, a1, a2, _, mem1⟩ => ?_
  rw [← mem1] at h
  refine (key_checked env frame h rfl pc1 link1 (by decide) sp1 (g1.trans thread)
    (a0.trans walk.engine) ⟨a1.trans kptr, a2.trans klen⟩).bind
    fun ⟨_, r2, m2⟩ ⟨⟨⟨pc2, sp2, g2⟩, h2, _⟩, nil⟩ => ?_
  change Served p lib _ _
  dsimp only at pc2 sp2 g2 h2 nil
  subst pc2
  refine .block (afterEmpty (r := r2) (env.seat h2.paused.frame frame) sp2
    (kept_of h2.paused.words) nil) fun u ⟨pc3, g3, walk3, used3, mem3⟩ => ?_
  rw [← mem3] at h2
  refine .block ((h2.pick rfl).back env frame pc3 (g3.trans g2) walk3 used3
    (Nat.le_of_lt turn.first) turn.second) fun v head => .done ⟨i, head, ?_⟩
  exact turn.unmatched (.inl none) (by rw [none]; exact ctx.checkEcdsa_nil ..)

end BtcLean.Impl.ISA.RV64.Multisig
