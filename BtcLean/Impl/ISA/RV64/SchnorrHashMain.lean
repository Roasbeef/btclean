import BtcLean.Impl.ISA.RV64.SchnorrHashAnnex
import BtcLean.Impl.ISA.RV64.SchnorrHashClose
import BtcLean.Impl.ISA.RV64.SchnorrHashScript
import BtcLean.Impl.ISA.RV64.SchnorrHashShare

/-!
  # RV64 SignatureHashSchnorr computes the BIP341 signature hash

  The routine writes the epoch byte and the fields of the message to a
  copy of the context for the tag. The digest is the tagged hash of the
  message.

  Checked claims:
  * The routine returns true and the reference hash when BIP341 defines
    one, for the key path and for tapscript.
  * It returns false when the hash type is not defined and when SINGLE
    has no output at the index of the input.
  * It fills the cache for the signed output with a valid entry.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension taproot)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots)
open ShaReply (argument)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell dst exec tx row cache_ coin data : Word} {s : State}
  {i : Nat} {input : TxIn} {outs : List TxOut} {out : TxOut} {kind : UInt8}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension} {ref : Tx}

/-- From its entry to its return, RV64 SignatureHashSchnorr computes the
BIP341 signature hash of the input at the given index. -/
theorem signatureHashSchnorr
    (r : Request p sp cell s dst exec tx row cache_ coin data i ref.body input outs out kind
      annex ext) :
    Served p (library p)
      (Reply p sp s dst exec i ref.body annex ext (taproot outs ref i kind annex ext)) s := by
  have in0 : Within routine [(0#64, 448)] := by decide
  have done := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have env1 := r.env.within done in0
  have ops1 := r.operands.after done in0
  have cached1 := r.prepared.after done in0
  have given1 := r.given.after done in0
  have entry := enter r.env r.top r.txArg r.indexArg r.versionArg r.cacheArg
    (r.operands.header.head 8 (by decide)) (r.operands.header.field 8 8 (by decide))
    r.operands.even r.operands.inputGap r.operands.inputCount r.operands.valid.1 r.thirteen
    r.inputInverse r.got r.gotEntry r.guard r.round (r.prepared.area.field 160 1 (by decide))
    r.prepared.ready (r.prepared.area.field 288 1 (by decide)) r.prepared.spent
  obtain ⟨s1, path1, pc1, top1, mem1, a8, a9, a18, a19, a20, a21, a22, a23, a25, a26, a3, a4⟩ :=
    entry
  have start : s = ⟨here, s.regs, s.mem⟩ := by
    obtain ⟨pc, regs, mem⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  rw [← start] at path1
  have pt : Point routine sp (started sp cell s) [] s1.regs 180#64 s1 :=
    ⟨pc1, top1, fun _ _ => rfl, by rw [mem1]; exact Changes.refl⟩
  have undefined (no : ¬MessageDefined ref.body outs i kind) :
      taproot outs ref i kind annex ext = none :=
    taproot_eq_none_of_not_messageDefined annex ext no
  refine .code path1 (opened (k := 64) env1 pt r.tagArea
    (r.tag.changes done (r.tagArea.2.clear in0)) (by rw [tagPrefix_length]) (by decide)
    fun s2 h2 => ?_)
  refine headed env1 ops1 h2 rfl a8 (a21.trans r.typeArg) (by decide)
    (fun bad u hu => ?_) (fun valid u2 m2 c2 slot2 h3 => ?_)
  · have fit : Within routine working := by decide
    refine r.close true hu (hu.mem.mono (local_total (by decide)))
      a23 ⟨a3, a4⟩ ?_ ?_ (given1.after hu.mem fit)
    all_goals
      rw [undefined fun d => by simp [d.1] at bad]
      simp
  have in2 : Within routine working := by decide
  refine shared (env1.within c2 in2) (cached1.after c2 in2) (given1.after c2 in2) valid slot2 h3
    rfl a18 (a19.trans r.execArg) a25 (by decide) fun u3 m3 c3 slot3 slot3' h4 => ?_
  have c13 := c2.trans c3
  have env3 := env1.within c13 in2
  have given3 := given1.after c13 in2
  refine pointed env3 (ops1.after c13 in2) (cached1.after c13 in2) h4 rfl a8 a18 rfl
    ((congrArg (·.truncate 32) a22).trans r.indexArg) a26 (by decide) fun u4 g4 k4 h5 => ?_
  have stay (j : Nat) (mem : j ∈ stable) : g4 j = _ := k4 j mem
  have r9 := (stay 9 (by decide)).trans (a9.trans r.versionArg)
  have r19 := (stay 19 (by decide)).trans (a19.trans r.execArg)
  have r20 := (stay 20 (by decide)).trans (a20.trans r.destArg)
  have r23 := (stay 23 (by decide)).trans a23
  have ctx : g4 24 = sp + ctxAt := stay 24 (by decide)
  have r27 : g4 27 = 1 := stay 27 (by decide)
  have fixed : g4 3 = s.regs 3 ∧ g4 4 = s.regs 4 :=
    ⟨(stay 3 (by decide)).trans a3, (stay 4 (by decide)).trans a4⟩
  refine annexed env3 given3 slot3' h5 ctx r19 (by decide) fun u5 h6 => ?_
  refine single env3 (ops1.after c13 in2) given3 r.five
    (((r.five.keep c13 in2).trans (r.five.keep done in0)).trans r.outputInverse) r.cacheWrite slot3
    h6 ctx ((stay 8 (by decide)).trans a8) ((stay 26 (by decide)).trans a26) r19 (by decide)
    (fun one no u hu => ?_) (fun found u6 g6 m6 k6 c6 env6 given6 h7 => ?_)
  · refine r.close true hu ((c13.mono (local_total (by decide))).trans
      (hu.mem.mono (local_total (by decide)))) r23 fixed ?_ ?_ (given3.after hu.mem (by decide))
    all_goals
      rw [undefined fun d => no (d.2.2 one)]
      simp
  have keep (j : Nat) (mem : j ∈ settled) : g6 j = g4 j := k6 j mem
  refine extended env6 given6.area given6.even given6.leaf h7 ((keep 24 (by decide)).trans ctx)
    ((keep 19 (by decide)).trans r19) ((keep 9 (by decide)).trans r9) (by decide)
    fun u7 h8 => ?_
  refine delivered env6 h8 ((keep 24 (by decide)).trans ctx) ((keep 20 (by decide)).trans r20)
    r.write r.dest fun u8 h9 digest => ?_
  have defined : MessageDefined ref.body outs i kind := ⟨valid, r.prepared.count, found⟩
  have sum := taproot_message annex ext defined r.operands.signed r.prepared.signed
  obtain ⟨hash, eq, bytes⟩ := Option.map_eq_some_iff.mp sum
  have given9 : ExecData p.readable routine.zone sp u8.mem exec i ref.body annex ext := by
    refine given6.keep h9.mem fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact r.apart.2
    · exact given6.area.2.clear (by decide) q mem
  refine r.close false h9 ?_ ((keep 23 (by decide)).trans r23)
    ⟨(keep 3 (by decide)).trans fixed.1, (keep 4 (by decide)).trans fixed.2⟩ ?_ ?_ given9
  · refine ((c13.mono (local_total (by decide))).trans (c6.mono fun q mem => ?_)).trans
      (h9.mem.mono fun q mem => ?_)
    · rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ mem)
      · exact local_total (by decide) q mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_self
      · exact local_total (by decide) q mem
  · rw [eq]
    exact (keep 27 (by decide)).trans r27
  · intro x at_
    obtain rfl := Option.some.inj (eq.symm.trans at_)
    rw [digest, bytes]
    simp only [message, header, List.append_assoc]

end BtcLean.Impl.ISA.RV64.SchnorrHash
