import C4.Builder.Channel
/-! Old local operations, not every possible operation of the common host.
The interpreter knows larger codes; the old admitted interface does not. -/
namespace C4.Builder.Capacity
open C4.Examples.Codec

def rawEncoders : List (List Nat) := [[16,0],[16,1]]
def rawDecoders : List (List Nat) := [[32,0],[32,1]]

def exchange (enc dec x : List Nat) : Option (List Nat) :=
 (interpret enc x).bind (interpret dec)

 theorem C4_T4_old_encoder_domain (code : List Nat) (h:code∈rawEncoders) :
    interpret code [0,1]=none := by
 simp only [rawEncoders,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl <;> decide

 theorem C4_T4_old_decoder_cannot_parse_pair (code : List Nat) (h:code∈rawDecoders) :
    interpret code [1,1,1]=none := by
 simp only [rawDecoders,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl <;> decide

 theorem C4_T4_new_encoder_capacity : interpret [17,1] [0,1]=some [1,1,1] := by decide
 theorem C4_T4_new_decoder_capacity : interpret [33,1] [1,1,1]=some [0,1] := by decide
 theorem C4_T4_new_pair_capacity (b a : Fin 2) :
    exchange [17,1] [33,1] [b.val,a.val]=some [b.val,a.val] := C4_T1_codec_frame b a

/-- Old successful local exchanges always return auxiliary zero. -/
 theorem C4_T4_old_output_aux_zero (enc dec x y : List Nat)
    (ha:enc∈rawEncoders) (hb:dec∈rawDecoders)
    (h:exchange enc dec x=some y) : ∃ b,y=[b,0] := by
 unfold exchange at h
 cases he:interpret enc x with
 | none=>simp [he] at h
 | some w=>
   simp only [he,Option.bind_some] at h
   simp only [rawDecoders,List.mem_cons,List.not_mem_nil,or_false] at hb
   rcases hb with rfl|rfl
   all_goals
     unfold interpret at h
     split at h
     · cases w with
       | nil=>simp at h
       | cons b tail=>
         cases tail with
         | nil=>simp at h;subst y;exact ⟨_,rfl⟩
         | cons c cs=>simp at h
     · simp at h

inductive OldPath : List Nat → List Nat → Prop
 | nil (x) : OldPath x x
 | cons {x y z enc dec} : enc∈rawEncoders → dec∈rawDecoders →
     exchange enc dec x=some y → OldPath y z → OldPath x z

 theorem C4_T4_old_words_preserve_aux0 {x y : List Nat}
    (h:OldPath x y) (hx:∃ b,x=[b,0]) : ∃ b,y=[b,0] := by
 revert hx
 induction h with
 | nil=>intro hx;exact hx
 | cons ha hb he tail ih=>intro _;exact ih (C4_T4_old_output_aux_zero _ _ _ _ ha hb he)

 theorem C4_T4_old_closure_separation (b : Nat) : ¬ OldPath [b,0] [0,1] := by
 intro h
 obtain ⟨v,hv⟩:=C4_T4_old_words_preserve_aux0 h ⟨b,rfl⟩
 simp at hv

/-- Formation dependency is relative to a declared program and initial store. -/
 theorem C4_T4_missing_return_blocks_every_admitted_word (ops : List Nat) (mask : Fin 2) :
    (C4.Builder.run .A none mask allRights ops fresh).next.committed=none :=
 C4_T4_all_words_need_input .A ops mask allRights

 theorem C4_T4_individually_funded_is_not_jointly_funded :
    16≤(36:Nat) ∧ 36≤(36:Nat) ∧ ¬ (16+36≤(36:Nat)) := by decide

 theorem C4_T4_credit_telescope (opening middle final paidA paidB : Nat)
    (ha:middle+paidA=opening) (hb:final+paidB=middle) :
    final+(paidA+paidB)=opening := by omega

 theorem C4_T4_one_credit_is_not_many (opening remaining successes : Nat)
    (h:remaining+successes=opening) : successes≤opening := by omega

end C4.Builder.Capacity
